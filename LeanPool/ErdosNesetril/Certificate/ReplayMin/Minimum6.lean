/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

namespace EN.Certificate.ReplayMin.Minimum6

/-- The active mask representatives in chunk 0. -/
def maskPiece0 : List (ActiveMask 4) := [0, 1, 3, 7, 15, 31, 35, 36, 37, 39, 44, 45, 47, 60, 61,
    63, 102, 103, 106, 107, 110, 111, 120, 121]
/-- The canonical mask fingerprints in chunk 0. -/
def fingerprintPiece0 : List Nat := [64157356732257942630, 64054172723204684618,
    58100990513175178276, 54951766780603297408, 47610624116614410175, 25399831647028068433,
    52781076439923988566, 57864439598265053454, 53320500348488693980, 47015620462009228612,
    50536961344985144428, 48361653407940546554, 41606392811653086713, 42719760754225745818,
    40141123161840688228, 29683599643152404843, 53479684963478969146, 41555248297059985574,
    49446577226383564722, 44914225846548561308, 47374333362788146210, 39211085968249198800,
    45034289031293453646, 49010650778927844590]

theorem fpMatches0 : maskPiece0.map maskFingerprint = fingerprintPiece0 := by
  decide +kernel

/-- The active mask representatives in chunk 1. -/
def maskPiece1 : List (ActiveMask 4) := [122, 123, 126, 127, 238, 239, 246, 247, 254, 255, 510,
    511, 615, 616, 617, 619, 623, 632, 633, 635, 639, 655, 656, 657]
/-- The canonical mask fingerprints in chunk 1. -/
def fingerprintPiece1 : List Nat := [41265718377945841164, 40700862061348296439,
    40822746140418974207, 31774357157268930042, 36609483562551496926, 34028443165283432030,
    36882717367607831106, 35475309081971944360, 34025000666655987429, 30011766871332019415,
    31509067927092280260, 41756907924876481500, 44844841065858599722, 48555004301119522502,
    43612937217759590518, 43781033591887001968, 46698894366505777864, 48076239909854670892,
    42485887631155254032, 43311864277684271545, 37946294969480675458, 38639064734132420987,
    45588157357439049138, 44382175137048257448]

theorem fpMatches1 : maskPiece1.map maskFingerprint = fingerprintPiece1 := by
  decide +kernel

/-- The active mask representatives in chunk 2. -/
def maskPiece2 : List (ActiveMask 4) := [659, 662, 663, 671, 684, 685, 687, 691, 692, 693, 694,
    695, 700, 701, 703, 750, 751, 758, 759, 760, 761, 762, 763, 766]
/-- The canonical mask fingerprints in chunk 2. -/
def fingerprintPiece2 : List Nat := [42678107077859150738, 38121571465017244806,
    37324321985292477526, 37004270866717398989, 51659221337984309760, 42629874240281030430,
    39374687596162372887, 46476892593541986654, 47397460043866653708, 46876826073632768736,
    38289530694409347082, 42632735128232092224, 43114704231868261254, 40085453478811451884,
    36424023142702517241, 37961304710199403642, 42328451216029187638, 41620554492224526194,
    47161333109686488340, 41540910110191724300, 35957487026235996191, 39192067506934102398,
    39383105180882652893, 41459239722470335725]

theorem fpMatches2 : maskPiece2.map maskFingerprint = fingerprintPiece2 := by
  decide +kernel

/-- The active mask representatives in chunk 3. -/
def maskPiece3 : List (ActiveMask 4) := [767, 920, 921, 922, 923, 926, 927, 954, 955, 956, 957,
    958, 959, 1022, 1023, 1743, 1749, 1751, 1759, 1775, 1780, 1781, 1783, 1788]
/-- The canonical mask fingerprints in chunk 3. -/
def fingerprintPiece3 : List Nat := [36995904336032941375, 47879316781424100398,
    32705475514516454494, 45796456058126726360, 33987866319830771203, 42879325985325147653,
    37168454522269834642, 42382939132765155962, 39309074738255793532, 38217518062879471224,
    36378316622193331104, 38573245827911230480, 36637355888792519362, 41639708914104281764,
    44039158826563781440, 34933974367642524227, 42416494029682821254, 40557200717542028344,
    30667439328137834933, 40637913232285529505, 37133428514696832538, 39856037311953715753,
    43947606007585087864, 39630208349621596084]

theorem fpMatches3 : maskPiece3.map maskFingerprint = fingerprintPiece3 := by
  decide +kernel

/-- The active mask representatives in chunk 4. -/
def maskPiece4 : List (ActiveMask 4) := [1789, 1791, 1880, 1881, 1883, 1884, 1885, 1887, 1915,
    1916, 1917, 1919, 2012, 2013, 2014, 2015, 2046, 2047, 4060, 4061, 4063, 4095, 5871, 5872]
/-- The canonical mask fingerprints in chunk 4. -/
def fingerprintPiece4 : List Nat := [40984747726103314862, 32923483925752892625,
    54634012077894237918, 39130181586774540832, 35422436336506107867, 49616382389792077030,
    41008991584138021329, 37147964647438282746, 36728002751493668661, 40022848658958713888,
    40289250060159980383, 37319170369997841712, 43309982509302821206, 40127702256599505606,
    41548533864906489604, 34319958273463909873, 42217251344966397449, 36084052070786620069,
    35714812436426470446, 40314119745952269100, 28553139460642081550, 33022647853860003732,
    42067249911457128455, 32745663682826406310]

theorem fpMatches4 : maskPiece4.map maskFingerprint = fingerprintPiece4 := by
  decide +kernel

/-- The active mask representatives in chunk 5. -/
def maskPiece5 : List (ActiveMask 4) := [5873, 5875, 5879, 5887, 5905, 5907, 5911, 5919, 5941,
    5943, 5948, 5949, 5950, 5951, 6007, 6010, 6011, 6014, 6015, 6142, 6143, 6654, 6655, 7071]
/-- The canonical mask fingerprints in chunk 5. -/
def fingerprintPiece5 : List Nat := [36405946945558600687, 43504530858210082546,
    45711945374959595664, 30904926337896543989, 57828049603883998698, 42670983298850774034,
    38478393178021608163, 36450341389912743230, 38493932062569415202, 40283415696102402938,
    36065304242927329484, 40082609780894024934, 41174289705339038256, 37696618250661887480,
    42925774469903185014, 40663590873871507843, 42551677898414754011, 44830523296755595954,
    35983669794339587453, 46352115917083298139, 31002008354949668211, 46810650640022012412,
    41361710467156810524, 38652408463527343688]

theorem fpMatches5 : maskPiece5.map maskFingerprint = fingerprintPiece5 := by
  decide +kernel

/-- The active mask representatives in chunk 6. -/
def maskPiece6 : List (ActiveMask 4) := [7100, 7101, 7103, 7166, 7167, 8157, 8159, 8191, 15870,
    15871, 16383, 32767]
/-- The canonical mask fingerprints in chunk 6. -/
def fingerprintPiece6 : List Nat := [45296895895039922202, 47668900138128595312,
    39406134795642588028, 49959303241530482830, 35293454780711428394, 50893779521485062762,
    37514521325201446442, 32767121430465516076, 52168105205245584756, 28285348456472677772,
    33456397127819871476, 67681251219287165868]

theorem fpMatches6 : maskPiece6.map maskFingerprint = fingerprintPiece6 := by
  decide +kernel

theorem headCheck0 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [0, 1]) ReplayGraph.Masks6.witnesses0 = true := by
  decide +kernel

theorem headCheck1 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [3, 7]) ReplayGraph.Masks6.witnesses1 = true := by
  decide +kernel

theorem headCheck2 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [15, 19]) ReplayGraph.Masks6.witnesses2 = true := by
  decide +kernel

theorem headCheck3 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [20, 21]) ReplayGraph.Masks6.witnesses3 = true := by
  decide +kernel

theorem headCheck4 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [23, 28]) ReplayGraph.Masks6.witnesses4 = true := by
  decide +kernel

theorem headCheck5 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [29, 31]) ReplayGraph.Masks6.witnesses5 = true := by
  decide +kernel

theorem headCheck6 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [54, 55]) ReplayGraph.Masks6.witnesses6 = true := by
  decide +kernel

theorem headCheck7 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [58, 59]) ReplayGraph.Masks6.witnesses7 = true := by
  decide +kernel

theorem headCheck8 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [62, 63]) ReplayGraph.Masks6.witnesses8 = true := by
  decide +kernel

theorem headCheck9 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [126, 127]) ReplayGraph.Masks6.witnesses9 = true := by
  decide +kernel

theorem headCheck10 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [183, 184]) ReplayGraph.Masks6.witnesses10 = true := by
  decide +kernel

theorem headCheck11 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [185, 187]) ReplayGraph.Masks6.witnesses11 = true := by
  decide +kernel

theorem headCheck12 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [191, 207]) ReplayGraph.Masks6.witnesses12 = true := by
  decide +kernel

theorem headCheck13 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [220, 221]) ReplayGraph.Masks6.witnesses13 = true := by
  decide +kernel

theorem headCheck14 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [223, 254]) ReplayGraph.Masks6.witnesses14 = true := by
  decide +kernel

theorem headCheck15 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [255, 495]) ReplayGraph.Masks6.witnesses15 = true := by
  decide +kernel

theorem headCheck16 : maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks
    (extensionMasks (n := 3) (by decide) [511, 1023]) ReplayGraph.Masks6.witnesses16 = true := by
  decide +kernel

/-- The canonical active masks split into fingerprint-aligned chunks. -/
def maskPieces : List (List (ActiveMask 4)) :=
  [maskPiece0, maskPiece1, maskPiece2, maskPiece3, maskPiece4, maskPiece5, maskPiece6]

/-- The chunked fingerprints in the order of the active-mask enumeration. -/
def fingerprintPieces : List (List Nat) :=
  [fingerprintPiece0, fingerprintPiece1, fingerprintPiece2, fingerprintPiece3,
    fingerprintPiece4, fingerprintPiece5, fingerprintPiece6]

theorem maskPieces_match : maskPieces.flatten = ReplayGraph.Masks6.masks.toList := by
  decide +kernel

theorem catalogueFingerprint : ReplayGraph.Masks6.masks.toList.map maskFingerprint =
    fingerprintPieces.flatten := by
  rw [← maskPieces_match]
  simp only [maskPieces, fingerprintPieces, List.flatten_cons, List.flatten_nil, List.map_append,
    List.map_nil, fpMatches0, fpMatches1, fpMatches2, fpMatches3, fpMatches4, fpMatches5,
      fpMatches6]

theorem allDistinct : fingerprintDistinct fingerprintPieces.flatten = true := by
  decide +kernel

theorem allHeadBounds : List.Forall₂ (fun cs ws =>
    maskHeadBoundOK (n := 3) (by decide) ReplayGraph.Masks6.masks cs ws = true)
    (ReplayGraph.Masks6.oldParts.map (extensionMasks (n := 3) (by decide))) [
      ReplayGraph.Masks6.witnesses0, ReplayGraph.Masks6.witnesses1,
      ReplayGraph.Masks6.witnesses2, ReplayGraph.Masks6.witnesses3,
      ReplayGraph.Masks6.witnesses4, ReplayGraph.Masks6.witnesses5,
      ReplayGraph.Masks6.witnesses6, ReplayGraph.Masks6.witnesses7,
      ReplayGraph.Masks6.witnesses8, ReplayGraph.Masks6.witnesses9,
      ReplayGraph.Masks6.witnesses10, ReplayGraph.Masks6.witnesses11,
      ReplayGraph.Masks6.witnesses12, ReplayGraph.Masks6.witnesses13,
      ReplayGraph.Masks6.witnesses14, ReplayGraph.Masks6.witnesses15,
      ReplayGraph.Masks6.witnesses16] := by
  unfold ReplayGraph.Masks6.oldParts
  simp only [List.map_cons, List.map_nil]
  refine List.Forall₂.cons headCheck0 ?_
  refine List.Forall₂.cons headCheck1 ?_
  refine List.Forall₂.cons headCheck2 ?_
  refine List.Forall₂.cons headCheck3 ?_
  refine List.Forall₂.cons headCheck4 ?_
  refine List.Forall₂.cons headCheck5 ?_
  refine List.Forall₂.cons headCheck6 ?_
  refine List.Forall₂.cons headCheck7 ?_
  refine List.Forall₂.cons headCheck8 ?_
  refine List.Forall₂.cons headCheck9 ?_
  refine List.Forall₂.cons headCheck10 ?_
  refine List.Forall₂.cons headCheck11 ?_
  refine List.Forall₂.cons headCheck12 ?_
  refine List.Forall₂.cons headCheck13 ?_
  refine List.Forall₂.cons headCheck14 ?_
  refine List.Forall₂.cons headCheck15 ?_
  refine List.Forall₂.cons headCheck16 ?_
  exact List.Forall₂.nil

theorem minimum : ∀ m ∈ ReplayGraph.Masks6.masks.toList, ∀ p, m ≤ permuteMask m p := by
  apply minimumMasks_of_headWitnesses (n := 3) (by decide) _ ReplayGraph.Masks6.masks _ _ _
    ReplayGraph.Masks5.cover Minimum5.minimum
    (fingerprintDistinct_sound _ _ catalogueFingerprint allDistinct) ReplayGraph.Masks6.checks
      allHeadBounds
  rw [← extensionMasks_flatten, ReplayGraph.Masks6.oldParts_eq]

end EN.Certificate.ReplayMin.Minimum6
