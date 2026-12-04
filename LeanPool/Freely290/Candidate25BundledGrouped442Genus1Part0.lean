/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.DetFiftyEightPeriodicFamily
public import LeanPool.Freely290.GroupedFrameKernels

/-! # Candidate 25 bundled grouped 442 genus 1 part 0

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate25BundledGrouped442Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![442, 136, 442], ![0, -272, -442], ![0, -170, 442]],
    ![![136, 442, 136], ![-272, 0, -714], ![-170, 0, 272]],
    ![![136, -306, 0], ![-272, -272, 442], ![-170, -170, -442]],
    ![![26, 390, 312], ![-52, 104, -1066], ![-208, -26, -286]],
    ![![26, -364, -286], ![-52, -156, 1014], ![-208, -182, 78]],
    ![![182, -234, 780], ![-156, -52, 910], ![-182, -208, 104]],
    ![![182, 416, -598], ![-156, -104, -1066], ![-182, 26, -286]],
    ![![390, 26, 676], ![104, -52, -910], ![-26, -208, -104]]]

/-- Certificate table entries 8 through 15. -/
def candidate25BundledGrouped442Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![390, 364, -286], ![104, 156, 1014], ![-26, 182, 78]],
    ![![78, 286, 1040], ![-104, 208, -650], ![-208, -26, 26]],
    ![![78, -208, -962], ![-104, -312, 546], ![-208, -182, -234]],
    ![![26, 312, -1014], ![-312, -208, -650], ![-182, 26, 26]],
    ![![26, -286, 1040], ![-312, -104, 338], ![-182, -208, -208]],
    ![![286, 78, 1248], ![208, -104, -338], ![-26, -208, 208]],
    ![![286, 208, -962], ![208, 312, 546], ![-26, 182, -234]],
    ![![65, 156, 1326], ![273, -52, 442], ![-39, -182, 442]]]

/-- Certificate table entries 16 through 23. -/
def candidate25BundledGrouped442Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![65, -91, -1261], ![273, 325, -169], ![-39, 143, -481]],
    ![![156, 65, 1417], ![-52, 273, 117], ![-182, -39, 299]],
    ![![156, 91, -1261], ![-52, -325, -169], ![-182, -143, -481]],
    ![![91, -65, 1417], ![-325, -273, 117], ![-143, 39, 299]],
    ![![91, 156, -1326], ![-325, -52, -442], ![-143, -182, -442]],
    ![![39, -364, -182], ![247, 52, 910], ![-65, -130, 598]],
    ![![39, 403, 221], ![247, 195, -663], ![-65, 65, -663]],
    ![![234, -104, 1118], ![52, 247, 715], ![-130, -65, 533]]]

/-- Certificate table entries 24 through 31. -/
def candidate25BundledGrouped442Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![234, 338, -884], ![52, -195, -663], ![-130, -65, -663]],
    ![![338, 104, 1118], ![-195, -247, 715], ![-65, 65, 533]],
    ![![338, 234, -780], ![-195, 52, -910], ![-65, -130, -598]],
    ![![34, 408, -306], ![-323, -119, -629], ![-17, 17, -731]],
    ![![34, -374, 340], ![-323, -204, 306], ![-17, -34, 714]],
    ![![340, -51, 765], ![-204, -323, 425], ![-34, -17, 697]],
    ![![391, 51, 765], ![119, 323, 425], ![-17, 17, 697]],
    ![![391, 340, -374], ![119, -204, -306], ![-17, -34, -714]]]

/-- Certificate table entries 32 through 39. -/
def candidate25BundledGrouped442Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![340, 391, -425], ![-204, 119, -629], ![-34, -17, -731]],
    ![![0, -374, -340], ![221, 153, -765], ![221, 51, 187]],
    ![![0, 374, 340], ![221, 68, 986], ![221, 170, 34]],
    ![![204, 425, -527], ![-68, 153, 765], ![-170, 51, -187]],
    ![![204, -221, 731], ![-68, -221, -833], ![-170, -221, 17]],
    ![![374, 0, 714], ![-153, -221, 833], ![-51, -221, -17]],
    ![![374, 374, -340], ![-153, 68, -986], ![-51, 170, -34]],
    ![![34, 408, -306], ![-204, -17, 731], ![102, 119, 629]]]

/-- Certificate table entries 40 through 47. -/
def candidate25BundledGrouped442Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![289, -68, -578], ![17, 204, -918], ![-119, -102, -646]],
    ![![289, 357, 867], ![17, -187, 935], ![-119, -17, 527]],
    ![![34, -374, 340], ![-204, -187, -935], ![102, -17, -527]],
    ![![357, 68, -578], ![-187, -204, -918], ![-17, 102, -646]],
    ![![357, 289, 935], ![-187, 17, 731], ![-17, -119, 629]],
    ![![19, -240, 1194], ![27, -248, -490], ![207, 14, 74]],
    ![![19, 259, -1175], ![27, 275, 517], ![207, 193, 133]],
    ![![86, 288, -1122], ![88, -173, -629], ![224, 82, -34]]]

/-- Certificate table entries 48 through 55. -/
def candidate25BundledGrouped442Genus1FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![202, -86, -920], ![48, -248, 626], ![-142, -224, -176]],
    ![![202, 288, 1122], ![48, 296, -578], ![-142, 82, 34]],
    ![![86, -202, 1208], ![88, 261, 717], ![224, 142, 258]],
    ![![226, -210, -204], ![24, -124, 1054], ![-142, -224, 136]],
    ![![226, 436, 430], ![24, 148, -1030], ![-142, 82, -278]],
    ![![234, -76, 1186], ![52, -236, -458], ![-130, -226, 142]],
    ![![24, 350, -836], ![-352, -124, -262], ![-110, -94, -662]],
    ![![24, -326, 860], ![-352, -228, -90], ![-110, -16, 552]]]

/-- Certificate table entries 56 through 63. -/
def candidate25BundledGrouped442Genus1FramesRows07 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![240, -19, -935], ![248, -27, 765], ![-14, -207, 119]],
    ![![240, 259, 1175], ![248, 275, -517], ![-14, 193, -133]],
    ![![76, -234, -876], ![236, -52, 746], ![226, 130, -46]],
    ![![76, 310, 952], ![236, 288, -510], ![226, 96, 272]],
    ![![14, 368, -694], ![124, -24, -906], ![224, 142, -54]],
    ![![14, -354, 708], ![124, 148, 1030], ![224, 82, 278]],
    ![![234, 310, -952], ![52, 288, 510], ![-130, 96, -272]],
    ![![206, -138, -744], ![173, -88, 890], ![-82, -224, 176]]]

/-- Certificate table entries 64 through 71. -/
def candidate25BundledGrouped442Genus1FramesRows08 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![206, 344, 950], ![173, 261, -717], ![-82, 142, -258]],
    ![![66, -188, -1054], ![-275, -27, -765], ![-193, -207, -119]],
    ![![66, 254, 1120], ![-275, -248, 490], ![-193, 14, -74]],
    ![![350, 24, -510], ![-124, -352, -34], ![-94, -110, -646]],
    ![![350, 326, 860], ![-124, 228, -90], ![-94, 16, 552]],
    ![![310, -134, 136], ![-228, -352, 34], ![-16, -110, 646]],
    ![![310, 444, 174], ![-228, 124, -262], ![-16, 94, -662]],
    ![![354, -14, -340], ![-148, -124, -1054], ![-82, -224, -136]]]

/-- Certificate table entries 72 through 74. -/
def candidate25BundledGrouped442Genus1FramesRows09 : Fin 3 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![354, 368, 694], ![-148, -24, 906], ![-82, 142, 54]],
    ![![214, 364, -830], ![-288, -52, -746], ![-96, 130, 46]],
    ![![214, -150, 1044], ![-288, -236, 458], ![-96, -226, -142]]]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 frames genus
certificate.
-/
def candidate25BundledGrouped442Genus1Frames (i : Fin 75) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate25BundledGrouped442Genus1FramesRows00
        candidate25BundledGrouped442Genus1FramesRows01)
      (Fin.append
        candidate25BundledGrouped442Genus1FramesRows02
        (Fin.append
          candidate25BundledGrouped442Genus1FramesRows03
          candidate25BundledGrouped442Genus1FramesRows04)))
    (Fin.append
      (Fin.append
        candidate25BundledGrouped442Genus1FramesRows05
        candidate25BundledGrouped442Genus1FramesRows06)
      (Fin.append
        candidate25BundledGrouped442Genus1FramesRows07
        (Fin.append
          candidate25BundledGrouped442Genus1FramesRows08
          candidate25BundledGrouped442Genus1FramesRows09)))) i

theorem candidate25BundledGrouped442Genus1Gram :
    ∀ i : Fin 75,
      scaledMatrixTransferCheck (detFiftyEightFamilySources 0)
          (detFiftyEightFamilySources 1) (candidate25BundledGrouped442Genus1Frames i)
          442 =
        true :=
  by decide +kernel

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 code
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2Code (j : ℕ) : ℕ :=
  (#[0, 0] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 mask set
0 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2MaskSet0 : List ℕ :=
  [37695704024775700086783, 37723374095953556471807, 37640581146722590687231]
/-- The residue classes or their indices for candidate 25 bundled grouped 442 genus 1 q 2 set. -/
def candidate25BundledGrouped442Genus1Q2Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped442Genus1Q2MaskSet0
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 442 genus 1 q 2 classes.
-/
def candidate25BundledGrouped442Genus1Q2Classes (r : ℕ) :=
  candidate25BundledGrouped442Genus1Q2Set (candidate25BundledGrouped442Genus1Q2Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 words
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2Words (j : ℕ) : ℕ :=
  (#[26132] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 masks
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2Masks (j : ℕ) : ℕ :=
  (#[37640581146722590687231, 37695704024775700086783, 37723374095953556471807] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 mask
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2Mask (i : ℕ) :=
  candidate25BundledGrouped442Genus1Q2Masks
    (((candidate25BundledGrouped442Genus1Q2Words (i / 32)) >>> (2 * (i % 32))) % 4)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 choice
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2Choice : SplitPrimeChart 2 → ℕ
  | .inl (a, b) => candidate25BundledGrouped442Genus1Q2Mask (2 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped442Genus1Q2Mask (4 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped442Genus1Q2Mask (if b then 6 else 7)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 code
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13Code (j : ℕ) : ℕ :=
  (#[0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13MaskSet0 : List ℕ :=
  [134217721, 134217722, 134217724, 4620693243586150392, 36929525741202178040,
    73805008289962917880, 147718069979057225720, 295219963874110341112,
    590295885125898993656, 1180591656451807641592, 9445021196321734787064,
    18890042392540256141304, 2371565727425906081784, 4743121743964981428216]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13MaskSet1 : List ℕ :=
  [134217723, 134217725, 134217726, 4620693243586150393, 4620693243586150394,
    4620693243586150396, 36929525741202178041, 36929525741202178042, 36929525741202178044,
    73805008289962917881, 73805008289962917882, 73805008289962917884,
    147718069979057225721, 147718069979057225722, 147718069979057225724,
    295219963874110341113, 295219963874110341114, 295219963874110341116,
    590295885125898993657, 590295885125898993658, 590295885125898993660,
    1180591656451807641593, 1180591656451807641594, 1180591656451807641596,
    9445021196321734787065, 9445021196321734787066, 9445021196321734787068,
    18890042392540256141305, 18890042392540256141306, 18890042392540256141308,
    2371565727425906081785, 2371565727425906081786, 2371565727425906081788,
    4743121743964981428217, 4743121743964981428218, 4743121743964981428220,
    41550218984654110712, 78425701533414850552, 110734534031030878200,
    152338763222509158392, 184647595720125186040, 221523078268885925880,
    299840657117562273784, 332149489615178301432, 369024972163939041272,
    442938033853033349112, 594916578369350926328, 627225410866966953976,
    664100893415727693816, 738013955104822001656, 885515848999875117048,
    1185212349695259574264, 1217521182192875601912, 1254396664741636341752,
    1328309726430730649592, 1475811620325783764984, 1770887541577572417528,
    9449641889565186719736, 9481950722062802747384, 9518826204611563487224,
    9592739266300657795064, 9740241160195710910456, 10035317081447499563000,
    10625612852773408210936, 18894663085783708073976, 18926971918281324101624,
    18963847400830084841464, 19037760462519179149304, 19185262356414232264696,
    19480338277666020917240, 20070634048991929565176, 28335063588861856710648,
    2376186420669358014456, 2408495253166974042104, 2445370735715734781944,
    2519283797404829089784, 2666785691299882205176, 2961861612551670857720,
    3552157383877579505656, 4747742437208433360888, 4780051269706049388536,
    4816926752254810128376, 4890839813943904436216, 5038341707838957551608,
    5333417629090746204152, 5923713400416654852088, 11816586923747506651128,
    14188142940286581997560, 21261608119966028005368, 23633164136505103351800,
    7114687471390753292280]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13MaskSet2 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 25 bundled grouped 442 genus 1 q 13 set. -/
def candidate25BundledGrouped442Genus1Q13Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped442Genus1Q13MaskSet0
  | 1 => candidate25BundledGrouped442Genus1Q13MaskSet1
  | 2 => candidate25BundledGrouped442Genus1Q13MaskSet2
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 442 genus 1 q 13 classes.
-/
def candidate25BundledGrouped442Genus1Q13Classes (r : ℕ) :=
  candidate25BundledGrouped442Genus1Q13Set (candidate25BundledGrouped442Genus1Q13Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 words
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13Words (j : ℕ) : ℕ :=
  (#[922482872182106845747958251401018286828355281554581435488208392,
          141513392299127748317375685307472900059806458287598477103606013869,
          1474381925870101807684552862302066746230941041818064584070660915294,
          19003934141175164065362729374288576103730617903297355802169783091237,
          4099372800225963196424509438488437829168324484529448963621622122211,
          3037183590991583171989385583946907569280191841576] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13MasksPart0 : Array ℕ :=
  #[0, 134217721, 134217722, 134217723, 134217724, 134217725, 134217726,
    4620693243586150392, 4620693243586150393, 4620693243586150394, 4620693243586150396,
    36929525741202178040, 36929525741202178041, 36929525741202178042,
    36929525741202178044, 41550218984654110712, 73805008289962917880,
    73805008289962917881, 73805008289962917882, 73805008289962917884,
    78425701533414850552, 110734534031030878200, 147718069979057225720,
    147718069979057225721, 147718069979057225722, 147718069979057225724,
    152338763222509158392, 184647595720125186040, 221523078268885925880,
    295219963874110341112, 295219963874110341113, 295219963874110341114,
    295219963874110341116, 299840657117562273784, 332149489615178301432,
    369024972163939041272, 442938033853033349112, 590295885125898993656,
    590295885125898993657, 590295885125898993658, 590295885125898993660,
    594916578369350926328, 627225410866966953976, 664100893415727693816,
    738013955104822001656, 885515848999875117048, 1180591656451807641592,
    1180591656451807641593, 1180591656451807641594, 1180591656451807641596,
    1185212349695259574264, 1217521182192875601912, 1254396664741636341752,
    1328309726430730649592, 1475811620325783764984, 1770887541577572417528,
    2371565727425906081784, 2371565727425906081785, 2371565727425906081786,
    2371565727425906081788, 2376186420669358014456, 2408495253166974042104,
    2445370735715734781944, 2519283797404829089784]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13MasksPart1 : Array ℕ :=
  #[2666785691299882205176, 2961861612551670857720, 3552157383877579505656,
    4743121743964981428216, 4743121743964981428217, 4743121743964981428218,
    4743121743964981428220, 4747742437208433360888, 4780051269706049388536,
    4816926752254810128376, 4890839813943904436216, 5038341707838957551608,
    5333417629090746204152, 5923713400416654852088, 7114687471390753292280,
    9445021196321734787064, 9445021196321734787065, 9445021196321734787066,
    9445021196321734787068, 9449641889565186719736, 9481950722062802747384,
    9518826204611563487224, 9592739266300657795064, 9740241160195710910456,
    10035317081447499563000, 10625612852773408210936, 11816586923747506651128,
    14188142940286581997560, 18890042392540256141304, 18890042392540256141305,
    18890042392540256141306, 18890042392540256141308, 18894663085783708073976,
    18926971918281324101624, 18963847400830084841464, 19037760462519179149304,
    19185262356414232264696, 19480338277666020917240, 20070634048991929565176,
    21261608119966028005368, 23633164136505103351800, 28335063588861856710648]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 masks
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped442Genus1Q13MasksPart0
    | 1 => candidate25BundledGrouped442Genus1Q13MasksPart1
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 mask
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13Mask (i : ℕ) :=
  candidate25BundledGrouped442Genus1Q13Masks
    (((candidate25BundledGrouped442Genus1Q13Words (i / 32)) >>> (7 * (i % 32))) % 128)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 choice
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13Choice : SplitPrimeChart 13 → ℕ
  | .inl (a, b) => candidate25BundledGrouped442Genus1Q13Mask (13 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped442Genus1Q13Mask (169 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped442Genus1Q13Mask (if b then 182 else 183)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 code
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17MaskSet0 : List ℕ :=
  [35184237871119, 35184237871127, 35184237871143, 35184237871175, 35184237871239,
    35184237871367, 35184237871623, 35184237872135, 35184237873159, 35184237875207,
    35184237879303, 35184237887495, 627768609192450981895, 1254671647647252086791,
    2513441113558694789127, 5017668671520475512839, 9456280265552512024583,
    18909101731406965637127]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17MaskSet1 : List ℕ :=
  [0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17MaskSet2 : List ℕ :=
  [35184237871135, 35184237871151, 35184237871159, 35184237871183, 35184237871191,
    35184237871207, 35184237871247, 35184237871255, 35184237871271, 35184237871303,
    35184237871375, 35184237871383, 35184237871399, 35184237871431, 35184237871495,
    35184237871631, 35184237871639, 35184237871655, 35184237871687, 35184237871751,
    35184237871879, 35184237872143, 35184237872151, 35184237872167, 35184237872199,
    35184237872263, 35184237872391, 35184237872647, 35184237873167, 35184237873175,
    35184237873191, 35184237873223, 35184237873287, 35184237873415, 35184237873671,
    35184237874183, 35184237875215, 35184237875223, 35184237875239, 35184237875271,
    35184237875335, 35184237875463, 35184237875719, 35184237876231, 35184237877255,
    35184237879311, 35184237879319, 35184237879335, 35184237879367, 35184237879431,
    35184237879559, 35184237879815, 35184237880327, 35184237881351, 35184237883399,
    35184237887503, 35184237887511, 35184237887527, 35184237887559, 35184237887623,
    35184237887751, 35184237888007, 35184237888519, 35184237889543, 35184237891591,
    35184237895687, 627768609192450981903, 627768609192450981911, 627768609192450981927,
    627768609192450981959, 627768609192450982023, 627768609192450982151,
    627768609192450982407, 627768609192450982919, 627768609192450983943,
    627768609192450985991, 627768609192450990087, 627768609192450998279,
    1254671647647252086799, 1254671647647252086807, 1254671647647252086823,
    1254671647647252086855, 1254671647647252086919, 1254671647647252087047,
    1254671647647252087303, 1254671647647252087815, 1254671647647252088839,
    1254671647647252090887, 1254671647647252094983, 1254671647647252103175,
    2513441113558694789135, 2513441113558694789143, 2513441113558694789159,
    2513441113558694789191, 2513441113558694789255, 2513441113558694789383,
    2513441113558694789639, 2513441113558694790151, 2513441113558694791175,
    2513441113558694793223, 2513441113558694797319, 2513441113558694805511,
    5017668671520475512847, 5017668671520475512855, 5017668671520475512871,
    5017668671520475512903, 5017668671520475512967, 5017668671520475513095,
    5017668671520475513351, 5017668671520475513863, 5017668671520475514887,
    5017668671520475516935, 5017668671520475521031, 5017668671520475529223,
    9456280265552512024591, 9456280265552512024599, 9456280265552512024615,
    9456280265552512024647, 9456280265552512024711, 9456280265552512024839,
    9456280265552512025095, 9456280265552512025607, 9456280265552512026631,
    9456280265552512028679, 9456280265552512032775, 9456280265552512040967,
    18909101731406965637135, 18909101731406965637143, 18909101731406965637159,
    18909101731406965637191, 18909101731406965637255, 18909101731406965637383,
    18909101731406965637639, 18909101731406965638151, 18909101731406965639175,
    18909101731406965641223, 18909101731406965645319, 18909101731406965653511,
    1882440221655465197575, 3141209687566907899911, 3768112726021709004807,
    5645437245528688623623, 6272340283983489728519, 7531109749894932430855,
    10084048839560725135367, 10710951878015526240263, 11969721343926968942599,
    14473948901888749666311, 19536870305415178747911, 20163773343869979852807,
    21422542809781422555143, 23926770367743203278855, 28365381961775239790599]
/-- The residue classes or their indices for candidate 25 bundled grouped 442 genus 1 q 17 set. -/
def candidate25BundledGrouped442Genus1Q17Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped442Genus1Q17MaskSet0
  | 1 => candidate25BundledGrouped442Genus1Q17MaskSet1
  | 2 => candidate25BundledGrouped442Genus1Q17MaskSet2
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 442 genus 1 q 17 classes.
-/
def candidate25BundledGrouped442Genus1Q17Classes (r : ℕ) :=
  candidate25BundledGrouped442Genus1Q17Set (candidate25BundledGrouped442Genus1Q17Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 words
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17Words (j : ℕ) : ℕ :=
  (#[61720318941976866030107638395744615251502115640277120760699006274704670499328,
          4617661705608173283899482254361667831100000855919366510510561628796755998064,
          81274978182100486340035611188951401975072667759195832297134743316486356992,
          90110935486805546281587224819787576264939544346143509897497844650184409247,
          136995395203099269244923808746634727321897587047820990677532085160302084096,
          92559323521489578899724141133455691438481121983297111586232436927439568955,
          180218400665923368990783224176556578835188638680308751825876276442015243149,
          47493801544412951039452637867797583853620468988321115904347353369320324340736,
          24534438341512645435219707674305606730676930433364827654390792506104372154960,
          8367613595128650230790202322740894393979306155] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17MasksPart0 : Array ℕ :=
  #[0, 35184237871119, 35184237871127, 35184237871135, 35184237871143, 35184237871151,
    35184237871159, 35184237871175, 35184237871183, 35184237871191, 35184237871207,
    35184237871239, 35184237871247, 35184237871255, 35184237871271, 35184237871303,
    35184237871367, 35184237871375, 35184237871383, 35184237871399, 35184237871431,
    35184237871495, 35184237871623, 35184237871631, 35184237871639, 35184237871655,
    35184237871687, 35184237871751, 35184237871879, 35184237872135, 35184237872143,
    35184237872151, 35184237872167, 35184237872199, 35184237872263, 35184237872391,
    35184237872647, 35184237873159, 35184237873167, 35184237873175, 35184237873191,
    35184237873223, 35184237873287, 35184237873415, 35184237873671, 35184237874183,
    35184237875207, 35184237875215, 35184237875223, 35184237875239, 35184237875271,
    35184237875335, 35184237875463, 35184237875719, 35184237876231, 35184237877255,
    35184237879303, 35184237879311, 35184237879319, 35184237879335, 35184237879367,
    35184237879431, 35184237879559, 35184237879815]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17MasksPart1 : Array ℕ :=
  #[35184237880327, 35184237881351, 35184237883399, 35184237887495, 35184237887503,
    35184237887511, 35184237887527, 35184237887559, 35184237887623, 35184237887751,
    35184237888007, 35184237888519, 35184237889543, 35184237891591, 35184237895687,
    627768609192450981895, 627768609192450981903, 627768609192450981911,
    627768609192450981927, 627768609192450981959, 627768609192450982023,
    627768609192450982151, 627768609192450982407, 627768609192450982919,
    627768609192450983943, 627768609192450985991, 627768609192450990087,
    627768609192450998279, 1254671647647252086791, 1254671647647252086799,
    1254671647647252086807, 1254671647647252086823, 1254671647647252086855,
    1254671647647252086919, 1254671647647252087047, 1254671647647252087303,
    1254671647647252087815, 1254671647647252088839, 1254671647647252090887,
    1254671647647252094983, 1254671647647252103175, 1882440221655465197575,
    2513441113558694789127, 2513441113558694789135, 2513441113558694789143,
    2513441113558694789159, 2513441113558694789191, 2513441113558694789255,
    2513441113558694789383, 2513441113558694789639, 2513441113558694790151,
    2513441113558694791175, 2513441113558694793223, 2513441113558694797319,
    2513441113558694805511, 3141209687566907899911, 3768112726021709004807,
    5017668671520475512839, 5017668671520475512847, 5017668671520475512855,
    5017668671520475512871, 5017668671520475512903, 5017668671520475512967,
    5017668671520475513095]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17MasksPart2 : Array ℕ :=
  #[5017668671520475513351, 5017668671520475513863, 5017668671520475514887,
    5017668671520475516935, 5017668671520475521031, 5017668671520475529223,
    5645437245528688623623, 6272340283983489728519, 7531109749894932430855,
    9456280265552512024583, 9456280265552512024591, 9456280265552512024599,
    9456280265552512024615, 9456280265552512024647, 9456280265552512024711,
    9456280265552512024839, 9456280265552512025095, 9456280265552512025607,
    9456280265552512026631, 9456280265552512028679, 9456280265552512032775,
    9456280265552512040967, 10084048839560725135367, 10710951878015526240263,
    11969721343926968942599, 14473948901888749666311, 18909101731406965637127,
    18909101731406965637135, 18909101731406965637143, 18909101731406965637159,
    18909101731406965637191, 18909101731406965637255, 18909101731406965637383,
    18909101731406965637639, 18909101731406965638151, 18909101731406965639175,
    18909101731406965641223, 18909101731406965645319, 18909101731406965653511,
    19536870305415178747911, 20163773343869979852807, 21422542809781422555143,
    23926770367743203278855, 28365381961775239790599]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 masks
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped442Genus1Q17MasksPart0
    | 1 => candidate25BundledGrouped442Genus1Q17MasksPart1
    | 2 => candidate25BundledGrouped442Genus1Q17MasksPart2
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 mask
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17Mask (i : ℕ) :=
  candidate25BundledGrouped442Genus1Q17Masks
    (((candidate25BundledGrouped442Genus1Q17Words (i / 32)) >>> (8 * (i % 32))) % 256)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 17 choice
genus certificate.
-/
def candidate25BundledGrouped442Genus1Q17Choice : SplitPrimeChart 17 → ℕ
  | .inl (a, b) => candidate25BundledGrouped442Genus1Q17Mask (17 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped442Genus1Q17Mask (289 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped442Genus1Q17Mask (if b then 306 else 307)

local instance candidate25BundledGrouped442Genus1Q2ChartPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 2 chart
check genus certificate.
-/
def candidate25BundledGrouped442Genus1Q2ChartCheck (r : SplitPrimeChart 2) :=
  groupedProjectiveCheck (detFiftyEightFamilySources 1)
    candidate25BundledGrouped442Genus1Frames candidate25BundledGrouped442Genus1Q2Classes
    (candidate25BundledGrouped442Genus1Q2Choice r) r

private theorem candidate25BundledGrouped442Genus1Q2Row0 :
    ∀ z : Fin 2, candidate25BundledGrouped442Genus1Q2ChartCheck (.inl (0, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped442Genus1Q2Row1 :
    ∀ z : Fin 2, candidate25BundledGrouped442Genus1Q2ChartCheck (.inl (1, z)) = true := by
  decide +kernel

theorem candidate25BundledGrouped442Genus1Q2Supports :
    GroupedCosetSupports (detFiftyEightFamilySources 1)
      candidate25BundledGrouped442Genus1Frames 2
      candidate25BundledGrouped442Genus1Q2Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _ candidate25BundledGrouped442Genus1Q2Choice
  · have h :
      ∀ a k : Fin 2,
        a.val ≠ 0 →
          candidate25BundledGrouped442Genus1Q2Code ((a.val ^ 2 * k.val) % 2) =
            candidate25BundledGrouped442Genus1Q2Code k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate25BundledGrouped442Genus1Q2Set (h a k ha)
  · intro r
    cases r with
    | inl pair =>
      rcases pair with ⟨a, z⟩
      fin_cases a
      · exact candidate25BundledGrouped442Genus1Q2Row0 z
      · exact candidate25BundledGrouped442Genus1Q2Row1 z
    | inr tail =>
      exact
        (by decide +kernel :
            ∀ t, candidate25BundledGrouped442Genus1Q2ChartCheck (.inr t) = true)
          tail

private abbrev candidate25BundledGrouped442Genus1Q13ClassesIndex :=
  candidate25BundledGrouped442Genus1Q13Code
private abbrev candidate25BundledGrouped442Genus1Q13ClassesGroup :=
  candidate25BundledGrouped442Genus1Q13Set

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
n genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsN (i : Fin 15) : Fin 3 → ℤ :=
  (#[![0, 1, 0], ![1, 0, 1], ![1, 1, 0], ![0, 0, 0], ![1, 12, 4], ![1, 2, 10],
          ![1, 7, 12], ![1, 12, 11], ![1, 2, 3], ![1, 7, 2], ![0, 1, 8], ![1, 1, 5],
          ![1, 0, 9], ![1, 10, 6], ![1, 4, 8]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
w genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsW (i : Fin 75) : Fin 3 → ℤ :=
  (#[![6, 1, 12], ![6, 1, 12], ![6, 1, 12], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 2, 9], ![8, 2, 9], ![2, 4, 5],
          ![1, 2, 9], ![1, 2, 9], ![2, 4, 5], ![3, 10, 12], ![10, 3, 1], ![9, 10, 12],
          ![9, 10, 12], ![10, 3, 1], ![10, 3, 1], ![8, 4, 11], ![3, 4, 11], ![3, 4, 11],
          ![8, 4, 11], ![6, 8, 9], ![6, 8, 9], ![6, 1, 12], ![6, 1, 12], ![8, 10, 3],
          ![7, 9, 1], ![7, 9, 1], ![8, 10, 3], ![5, 11, 1], ![5, 11, 1], ![2, 11, 8],
          ![11, 12, 7], ![11, 12, 7], ![6, 1, 12], ![6, 1, 12], ![11, 2, 5], ![11, 2, 5],
          ![1, 7, 3], ![1, 7, 3], ![11, 2, 5], ![11, 4, 9], ![11, 4, 9], ![1, 11, 2],
          ![1, 11, 2], ![12, 6, 10], ![12, 6, 10], ![11, 6, 10], ![11, 6, 10], ![3, 8, 9],
          ![3, 8, 9], ![6, 11, 8], ![6, 11, 8]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
labels part 0 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsLabelsPart0 : Array ℕ :=
  #[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5,
    6, 7, 8, 9, 10, 10, 11, 12, 12, 11, 4, 7, 8, 5, 6, 9, 4, 5, 13, 13, 14, 14, 13, 14,
    10, 9, 6, 7, 8, 12, 11, 14, 13, 10, 14]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
labels part 1 genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsLabelsPart1 : Array ℕ :=
  #[13, 6, 9, 8, 7, 5, 4, 14, 13, 12, 11]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
labels genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsLabels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped442Genus1Q13KernelsLabelsPart0
    | 1 => candidate25BundledGrouped442Genus1Q13KernelsLabelsPart1
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
kind genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsKind (i : Fin 75) : Fin 15 :=
  ⟨candidate25BundledGrouped442Genus1Q13KernelsLabels i.val % 15,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
cols genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsCols (i : Fin 15) : ℕ :=
  (#[0x1, 0x2, 0x4, 0x7fffff8, 0x400000208008000000, 0x200000440010000000,
          0x20080080020000000, 0x100100010040000000, 0x80200020080000000,
          0x40040100100000000, 0x4020000600000000, 0x4000800004800000000,
          0x2000400003000000000, 0x1012009800000000000, 0x809016000000000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
k genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsK :
    GroupedFrameKernels 13 15 candidate25BundledGrouped442Genus1Frames
    where
  normal := candidate25BundledGrouped442Genus1Q13KernelsN
  weight := candidate25BundledGrouped442Genus1Q13KernelsW
  kind := candidate25BundledGrouped442Genus1Q13KernelsKind
  column := candidate25BundledGrouped442Genus1Q13KernelsCols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
val genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsVal (i : Fin 106) : ℕ :=
  (#[0x0, 0x7fffff9, 0x7fffffa, 0x7fffffb, 0x7fffffc, 0x7fffffd, 0x7fffffe,
          0x4020000607fffff8, 0x4020000607fffff9, 0x4020000607fffffa, 0x4020000607fffffc,
          0x20080080027fffff8, 0x20080080027fffff9, 0x20080080027fffffa,
          0x20080080027fffffc, 0x240a0080627fffff8, 0x40040100107fffff8,
          0x40040100107fffff9, 0x40040100107fffffa, 0x40040100107fffffc,
          0x44060100707fffff8, 0x600c0180127fffff8, 0x80200020087fffff8,
          0x80200020087fffff9, 0x80200020087fffffa, 0x80200020087fffffc,
          0x84220020687fffff8, 0xa02800a00a7fffff8, 0xc0240120187fffff8,
          0x100100010047fffff8, 0x100100010047fffff9, 0x100100010047fffffa,
          0x100100010047fffffc, 0x104120010647fffff8, 0x120180090067fffff8,
          0x140140110147fffff8, 0x1803000300c7fffff8, 0x200000440017fffff8,
          0x200000440017fffff9, 0x200000440017fffffa, 0x200000440017fffffc,
          0x204020440617fffff8, 0x2200804c0037fffff8, 0x240040540117fffff8,
          0x280200460097fffff8, 0x300100450057fffff8, 0x40000020800ffffff8,
          0x40000020800ffffff9, 0x40000020800ffffffa, 0x40000020800ffffffc,
          0x40402020860ffffff8, 0x42008028802ffffff8, 0x44004030810ffffff8,
          0x48020022808ffffff8, 0x50010021804ffffff8, 0x60000064801ffffff8,
          0x809016000007fffff8, 0x809016000007fffff9, 0x809016000007fffffa,
          0x809016000007fffffc, 0x80d036000607fffff8, 0x829096080027fffff8,
          0x849056100107fffff8, 0x889216020087fffff8, 0x909116010047fffff8,
          0xa09016440017fffff8, 0xc0901620800ffffff8, 0x1012009800007fffff8,
          0x1012009800007fffff9, 0x1012009800007fffffa, 0x1012009800007fffffc,
          0x1016029800607fffff8, 0x1032089880027fffff8, 0x1052049900107fffff8,
          0x1092209820087fffff8, 0x1112109810047fffff8, 0x1212009c40017fffff8,
          0x1412009a0800ffffff8, 0x181b01f800007fffff8, 0x2000400003007fffff8,
          0x2000400003007fffff9, 0x2000400003007fffffa, 0x2000400003007fffffc,
          0x2004420003607fffff8, 0x2020480083027fffff8, 0x2040440103107fffff8,
          0x2080600023087fffff8, 0x2100500013047fffff8, 0x2200400443017fffff8,
          0x240040020b00ffffff8, 0x2809416003007fffff8, 0x3012409803007fffff8,
          0x4000800004807fffff8, 0x4000800004807fffff9, 0x4000800004807fffffa,
          0x4000800004807fffffc, 0x4004820004e07fffff8, 0x4020880084827fffff8,
          0x4040840104907fffff8, 0x4080a00024887fffff8, 0x4100900014847fffff8,
          0x4200800444817fffff8, 0x440080020c80ffffff8, 0x4809816004807fffff8,
          0x5012809804807fffff8, 0x6000c00007807fffff8] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
active genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsActive (i : Fin 106) : List (Fin 15) :=
  (#[[], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [3, 10], [0, 3, 10],
          [1, 3, 10], [2, 3, 10], [3, 6], [0, 3, 6], [1, 3, 6], [2, 3, 6], [3, 6, 10],
          [3, 9], [0, 3, 9], [1, 3, 9], [2, 3, 9], [3, 9, 10], [3, 6, 9], [3, 8],
          [0, 3, 8], [1, 3, 8], [2, 3, 8], [3, 8, 10], [3, 6, 8], [3, 8, 9], [3, 7],
          [0, 3, 7], [1, 3, 7], [2, 3, 7], [3, 7, 10], [3, 6, 7], [3, 7, 9], [3, 7, 8],
          [3, 5], [0, 3, 5], [1, 3, 5], [2, 3, 5], [3, 5, 10], [3, 5, 6], [3, 5, 9],
          [3, 5, 8], [3, 5, 7], [3, 4], [0, 3, 4], [1, 3, 4], [2, 3, 4], [3, 4, 10],
          [3, 4, 6], [3, 4, 9], [3, 4, 8], [3, 4, 7], [3, 4, 5], [3, 14], [0, 3, 14],
          [1, 3, 14], [2, 3, 14], [3, 10, 14], [3, 6, 14], [3, 9, 14], [3, 8, 14],
          [3, 7, 14], [3, 5, 14], [3, 4, 14], [3, 13], [0, 3, 13], [1, 3, 13], [2, 3, 13],
          [3, 10, 13], [3, 6, 13], [3, 9, 13], [3, 8, 13], [3, 7, 13], [3, 5, 13],
          [3, 4, 13], [3, 13, 14], [3, 12], [0, 3, 12], [1, 3, 12], [2, 3, 12],
          [3, 10, 12], [3, 6, 12], [3, 9, 12], [3, 8, 12], [3, 7, 12], [3, 5, 12],
          [3, 4, 12], [3, 12, 14], [3, 12, 13], [3, 11], [0, 3, 11], [1, 3, 11],
          [2, 3, 11], [3, 10, 11], [3, 6, 11], [3, 9, 11], [3, 8, 11], [3, 7, 11],
          [3, 5, 11], [3, 4, 11], [3, 11, 14], [3, 11, 13], [3, 11, 12]] :
        Array (List (Fin 15))).getD
    i.val []

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
m genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsM :
    GroupedKernelMasks candidate25BundledGrouped442Genus1Q13KernelsK 106
    where
  mask := candidate25BundledGrouped442Genus1Q13KernelsVal
  active := candidate25BundledGrouped442Genus1Q13KernelsActive
  covered := by decide +kernel

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
words genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsWords (j : ℕ) : ℕ :=
  (#[922482872182106845747958251401018286828355281554581435488208392,
          141513392299127748317375685307472900059806458287598477103606013869,
          1474381925870101807684552862302066746230941041818064584070660915294,
          19003934141175164065362729374288576103730617903297355802169783091237,
          4099372800225963196424509438488437829168324484529448963621622122211,
          3037183590991583171989385583946907569280191841576] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
at genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsAt (n : ℕ) : Fin 106 :=
  ⟨(((candidate25BundledGrouped442Genus1Q13KernelsWords (n / 32)) >>> (7 * (n % 32))) %
        128) %
      106,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 442 genus 1 q 13 kernels
id genus certificate.
-/
def candidate25BundledGrouped442Genus1Q13KernelsId : SplitPrimeChart 13 → Fin 106
  | .inl (a, b) => candidate25BundledGrouped442Genus1Q13KernelsAt (13 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped442Genus1Q13KernelsAt (169 + z.val)
  | .inr (.inr b) =>
    candidate25BundledGrouped442Genus1Q13KernelsAt (if b then 182 else 183)

local instance candidate25BundledGrouped442Genus1Q13KernelsPrime : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private def candidate25BundledGrouped442Genus1Q13KernelsTest (v : SplitPrimeChart 13) :
    Bool :=
  let x := splitPrimeChartVector v
  let k : ZMod 13 := matrixValue (detFiftyEightFamilySources 1) x
  (candidate25BundledGrouped442Genus1Q13Classes k.val).contains
      (candidate25BundledGrouped442Genus1Q13KernelsM.mask
        (candidate25BundledGrouped442Genus1Q13KernelsId v)) &&
    candidate25BundledGrouped442Genus1Q13KernelsM.check
      (candidate25BundledGrouped442Genus1Q13KernelsId v) x

private theorem candidate25BundledGrouped442Genus1Q13KernelsRow0 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (0, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow1 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (1, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow2 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (2, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow3 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (3, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow4 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (4, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow5 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (5, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow6 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (6, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow7 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (7, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow8 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (8, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow9 :
    ∀ b : Fin 13, candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (9, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow10 :
    ∀ b : Fin 13,
      candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (10, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow11 :
    ∀ b : Fin 13,
      candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (11, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsRow12 :
    ∀ b : Fin 13,
      candidate25BundledGrouped442Genus1Q13KernelsTest (.inl (12, b)) = true :=
  by decide +kernel
private theorem candidate25BundledGrouped442Genus1Q13KernelsChecked
    (v : SplitPrimeChart 13) :
    candidate25BundledGrouped442Genus1Q13KernelsTest v = true := by
  cases v with
  | inl p =>
    obtain ⟨a, b⟩ := p
    fin_cases a
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow0 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow1 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow2 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow3 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow4 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow5 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow6 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow7 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow8 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow9 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow10 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow11 b
    · exact candidate25BundledGrouped442Genus1Q13KernelsRow12 b
  | inr t =>
    exact
      (by decide +kernel :
          ∀ z, candidate25BundledGrouped442Genus1Q13KernelsTest (.inr z) = true)
        t

theorem candidate25BundledGrouped442Genus1Q13KernelsSupports :
    GroupedCosetSupports (detFiftyEightFamilySources 1)
      candidate25BundledGrouped442Genus1Frames 13
      candidate25BundledGrouped442Genus1Q13Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _
      (fun r ↦
        candidate25BundledGrouped442Genus1Q13KernelsM.mask
          (candidate25BundledGrouped442Genus1Q13KernelsId r))
  · have h :
      ∀ a k : Fin 13,
        a.val ≠ 0 →
          candidate25BundledGrouped442Genus1Q13ClassesIndex ((a.val ^ 2 * k.val) % 13) =
            candidate25BundledGrouped442Genus1Q13ClassesIndex k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate25BundledGrouped442Genus1Q13ClassesGroup (h a k ha)
  · intro r
    obtain ⟨h₁, h₂⟩ :=
      Bool.and_eq_true_iff.mp (candidate25BundledGrouped442Genus1Q13KernelsChecked r)
    exact
      Bool.and_eq_true_iff.mpr
        ⟨h₁,
          decide_eq_true
            (candidate25BundledGrouped442Genus1Q13KernelsM.check_sound _ _ h₂)⟩

theorem candidate25BundledGrouped442Genus1Q13Supports :
    GroupedCosetSupports (detFiftyEightFamilySources 1)
      candidate25BundledGrouped442Genus1Frames 13
      candidate25BundledGrouped442Genus1Q13Classes :=
  candidate25BundledGrouped442Genus1Q13KernelsSupports

end Freely290
