/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints00


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints03


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints06


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints09


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints12


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints15


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints18


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Fingerprints21


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Head02


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Head05


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Head08


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Head11


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Head14


public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7Head17

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

namespace EN.Certificate.ReplayMin.Minimum7

/-- The canonical active masks split into fingerprint-aligned chunks. -/
def maskPieces : List (List (ActiveMask 5)) :=
  [maskPiece0, maskPiece1, maskPiece2, maskPiece3, maskPiece4, maskPiece5, maskPiece6,
    maskPiece7, maskPiece8, maskPiece9, maskPiece10, maskPiece11, maskPiece12, maskPiece13,
    maskPiece14, maskPiece15, maskPiece16, maskPiece17, maskPiece18, maskPiece19, maskPiece20,
    maskPiece21, maskPiece22, maskPiece23, maskPiece24, maskPiece25, maskPiece26, maskPiece27,
    maskPiece28, maskPiece29, maskPiece30, maskPiece31, maskPiece32, maskPiece33, maskPiece34,
    maskPiece35, maskPiece36, maskPiece37, maskPiece38, maskPiece39, maskPiece40, maskPiece41,
    maskPiece42, maskPiece43, maskPiece44, maskPiece45, maskPiece46, maskPiece47, maskPiece48,
    maskPiece49, maskPiece50, maskPiece51, maskPiece52, maskPiece53, maskPiece54, maskPiece55,
    maskPiece56, maskPiece57, maskPiece58, maskPiece59, maskPiece60, maskPiece61, maskPiece62,
    maskPiece63, maskPiece64, maskPiece65, maskPiece66, maskPiece67, maskPiece68, maskPiece69,
    maskPiece70, maskPiece71, maskPiece72, maskPiece73, maskPiece74, maskPiece75, maskPiece76,
    maskPiece77, maskPiece78, maskPiece79, maskPiece80, maskPiece81, maskPiece82, maskPiece83,
    maskPiece84, maskPiece85, maskPiece86]

/-- The chunked fingerprints in the order of the active-mask enumeration. -/
def fingerprintPieces : List (List Nat) :=
  [fingerprintPiece0, fingerprintPiece1, fingerprintPiece2, fingerprintPiece3,
    fingerprintPiece4, fingerprintPiece5, fingerprintPiece6, fingerprintPiece7,
    fingerprintPiece8, fingerprintPiece9, fingerprintPiece10, fingerprintPiece11,
    fingerprintPiece12, fingerprintPiece13, fingerprintPiece14, fingerprintPiece15,
    fingerprintPiece16, fingerprintPiece17, fingerprintPiece18, fingerprintPiece19,
    fingerprintPiece20, fingerprintPiece21, fingerprintPiece22, fingerprintPiece23,
    fingerprintPiece24, fingerprintPiece25, fingerprintPiece26, fingerprintPiece27,
    fingerprintPiece28, fingerprintPiece29, fingerprintPiece30, fingerprintPiece31,
    fingerprintPiece32, fingerprintPiece33, fingerprintPiece34, fingerprintPiece35,
    fingerprintPiece36, fingerprintPiece37, fingerprintPiece38, fingerprintPiece39,
    fingerprintPiece40, fingerprintPiece41, fingerprintPiece42, fingerprintPiece43,
    fingerprintPiece44, fingerprintPiece45, fingerprintPiece46, fingerprintPiece47,
    fingerprintPiece48, fingerprintPiece49, fingerprintPiece50, fingerprintPiece51,
    fingerprintPiece52, fingerprintPiece53, fingerprintPiece54, fingerprintPiece55,
    fingerprintPiece56, fingerprintPiece57, fingerprintPiece58, fingerprintPiece59,
    fingerprintPiece60, fingerprintPiece61, fingerprintPiece62, fingerprintPiece63,
    fingerprintPiece64, fingerprintPiece65, fingerprintPiece66, fingerprintPiece67,
    fingerprintPiece68, fingerprintPiece69, fingerprintPiece70, fingerprintPiece71,
    fingerprintPiece72, fingerprintPiece73, fingerprintPiece74, fingerprintPiece75,
    fingerprintPiece76, fingerprintPiece77, fingerprintPiece78, fingerprintPiece79,
    fingerprintPiece80, fingerprintPiece81, fingerprintPiece82, fingerprintPiece83,
    fingerprintPiece84, fingerprintPiece85, fingerprintPiece86]

theorem maskPieces_match : maskPieces.flatten = ReplayGraph.Masks7.masks.toList := by
  decide +kernel

theorem catalogueFingerprint : ReplayGraph.Masks7.masks.toList.map maskFingerprint =
    fingerprintPieces.flatten := by
  rw [← maskPieces_match]
  simp only [maskPieces, fingerprintPieces, List.flatten_cons, List.flatten_nil, List.map_append,
    List.map_nil, fpMatches0, fpMatches1, fpMatches2, fpMatches3, fpMatches4, fpMatches5,
      fpMatches6, fpMatches7, fpMatches8, fpMatches9, fpMatches10, fpMatches11, fpMatches12,
      fpMatches13, fpMatches14, fpMatches15, fpMatches16, fpMatches17, fpMatches18, fpMatches19,
      fpMatches20, fpMatches21, fpMatches22, fpMatches23, fpMatches24, fpMatches25, fpMatches26,
      fpMatches27, fpMatches28, fpMatches29, fpMatches30, fpMatches31, fpMatches32, fpMatches33,
      fpMatches34, fpMatches35, fpMatches36, fpMatches37, fpMatches38, fpMatches39, fpMatches40,
      fpMatches41, fpMatches42, fpMatches43, fpMatches44, fpMatches45, fpMatches46, fpMatches47,
      fpMatches48, fpMatches49, fpMatches50, fpMatches51, fpMatches52, fpMatches53, fpMatches54,
      fpMatches55, fpMatches56, fpMatches57, fpMatches58, fpMatches59, fpMatches60, fpMatches61,
      fpMatches62, fpMatches63, fpMatches64, fpMatches65, fpMatches66, fpMatches67, fpMatches68,
      fpMatches69, fpMatches70, fpMatches71, fpMatches72, fpMatches73, fpMatches74, fpMatches75,
      fpMatches76, fpMatches77, fpMatches78, fpMatches79, fpMatches80, fpMatches81, fpMatches82,
      fpMatches83, fpMatches84, fpMatches85, fpMatches86]

theorem allDistinct : fingerprintDistinct fingerprintPieces.flatten = true := by
  decide +kernel

theorem allHeadBounds : List.Forall₂ (fun cs ws =>
    maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks cs ws = true)
    (ReplayGraph.Masks7.oldParts.map (extensionMasks (n := 4) (by decide))) [
      ReplayGraph.Masks7.witnesses0, ReplayGraph.Masks7.witnesses1,
      ReplayGraph.Masks7.witnesses2, ReplayGraph.Masks7.witnesses3,
      ReplayGraph.Masks7.witnesses4, ReplayGraph.Masks7.witnesses5,
      ReplayGraph.Masks7.witnesses6, ReplayGraph.Masks7.witnesses7,
      ReplayGraph.Masks7.witnesses8, ReplayGraph.Masks7.witnesses9,
      ReplayGraph.Masks7.witnesses10, ReplayGraph.Masks7.witnesses11,
      ReplayGraph.Masks7.witnesses12, ReplayGraph.Masks7.witnesses13,
      ReplayGraph.Masks7.witnesses14, ReplayGraph.Masks7.witnesses15,
      ReplayGraph.Masks7.witnesses16, ReplayGraph.Masks7.witnesses17,
      ReplayGraph.Masks7.witnesses18, ReplayGraph.Masks7.witnesses19,
      ReplayGraph.Masks7.witnesses20, ReplayGraph.Masks7.witnesses21,
      ReplayGraph.Masks7.witnesses22, ReplayGraph.Masks7.witnesses23,
      ReplayGraph.Masks7.witnesses24, ReplayGraph.Masks7.witnesses25,
      ReplayGraph.Masks7.witnesses26, ReplayGraph.Masks7.witnesses27,
      ReplayGraph.Masks7.witnesses28, ReplayGraph.Masks7.witnesses29,
      ReplayGraph.Masks7.witnesses30, ReplayGraph.Masks7.witnesses31,
      ReplayGraph.Masks7.witnesses32, ReplayGraph.Masks7.witnesses33,
      ReplayGraph.Masks7.witnesses34, ReplayGraph.Masks7.witnesses35,
      ReplayGraph.Masks7.witnesses36, ReplayGraph.Masks7.witnesses37,
      ReplayGraph.Masks7.witnesses38, ReplayGraph.Masks7.witnesses39,
      ReplayGraph.Masks7.witnesses40, ReplayGraph.Masks7.witnesses41,
      ReplayGraph.Masks7.witnesses42, ReplayGraph.Masks7.witnesses43,
      ReplayGraph.Masks7.witnesses44, ReplayGraph.Masks7.witnesses45,
      ReplayGraph.Masks7.witnesses46, ReplayGraph.Masks7.witnesses47,
      ReplayGraph.Masks7.witnesses48, ReplayGraph.Masks7.witnesses49,
      ReplayGraph.Masks7.witnesses50, ReplayGraph.Masks7.witnesses51,
      ReplayGraph.Masks7.witnesses52, ReplayGraph.Masks7.witnesses53,
      ReplayGraph.Masks7.witnesses54, ReplayGraph.Masks7.witnesses55,
      ReplayGraph.Masks7.witnesses56, ReplayGraph.Masks7.witnesses57,
      ReplayGraph.Masks7.witnesses58, ReplayGraph.Masks7.witnesses59,
      ReplayGraph.Masks7.witnesses60, ReplayGraph.Masks7.witnesses61,
      ReplayGraph.Masks7.witnesses62, ReplayGraph.Masks7.witnesses63,
      ReplayGraph.Masks7.witnesses64, ReplayGraph.Masks7.witnesses65,
      ReplayGraph.Masks7.witnesses66, ReplayGraph.Masks7.witnesses67,
      ReplayGraph.Masks7.witnesses68, ReplayGraph.Masks7.witnesses69,
      ReplayGraph.Masks7.witnesses70, ReplayGraph.Masks7.witnesses71,
      ReplayGraph.Masks7.witnesses72, ReplayGraph.Masks7.witnesses73,
      ReplayGraph.Masks7.witnesses74, ReplayGraph.Masks7.witnesses75,
      ReplayGraph.Masks7.witnesses76, ReplayGraph.Masks7.witnesses77,
      ReplayGraph.Masks7.witnesses78, ReplayGraph.Masks7.witnesses79,
      ReplayGraph.Masks7.witnesses80, ReplayGraph.Masks7.witnesses81,
      ReplayGraph.Masks7.witnesses82, ReplayGraph.Masks7.witnesses83,
      ReplayGraph.Masks7.witnesses84, ReplayGraph.Masks7.witnesses85,
      ReplayGraph.Masks7.witnesses86, ReplayGraph.Masks7.witnesses87,
      ReplayGraph.Masks7.witnesses88, ReplayGraph.Masks7.witnesses89,
      ReplayGraph.Masks7.witnesses90, ReplayGraph.Masks7.witnesses91,
      ReplayGraph.Masks7.witnesses92, ReplayGraph.Masks7.witnesses93,
      ReplayGraph.Masks7.witnesses94, ReplayGraph.Masks7.witnesses95,
      ReplayGraph.Masks7.witnesses96, ReplayGraph.Masks7.witnesses97,
      ReplayGraph.Masks7.witnesses98, ReplayGraph.Masks7.witnesses99,
      ReplayGraph.Masks7.witnesses100, ReplayGraph.Masks7.witnesses101,
      ReplayGraph.Masks7.witnesses102, ReplayGraph.Masks7.witnesses103,
      ReplayGraph.Masks7.witnesses104, ReplayGraph.Masks7.witnesses105,
      ReplayGraph.Masks7.witnesses106, ReplayGraph.Masks7.witnesses107,
      ReplayGraph.Masks7.witnesses108, ReplayGraph.Masks7.witnesses109,
      ReplayGraph.Masks7.witnesses110, ReplayGraph.Masks7.witnesses111,
      ReplayGraph.Masks7.witnesses112, ReplayGraph.Masks7.witnesses113,
      ReplayGraph.Masks7.witnesses114, ReplayGraph.Masks7.witnesses115,
      ReplayGraph.Masks7.witnesses116, ReplayGraph.Masks7.witnesses117,
      ReplayGraph.Masks7.witnesses118, ReplayGraph.Masks7.witnesses119,
      ReplayGraph.Masks7.witnesses120, ReplayGraph.Masks7.witnesses121,
      ReplayGraph.Masks7.witnesses122, ReplayGraph.Masks7.witnesses123,
      ReplayGraph.Masks7.witnesses124, ReplayGraph.Masks7.witnesses125,
      ReplayGraph.Masks7.witnesses126, ReplayGraph.Masks7.witnesses127,
      ReplayGraph.Masks7.witnesses128, ReplayGraph.Masks7.witnesses129,
      ReplayGraph.Masks7.witnesses130, ReplayGraph.Masks7.witnesses131,
      ReplayGraph.Masks7.witnesses132, ReplayGraph.Masks7.witnesses133,
      ReplayGraph.Masks7.witnesses134, ReplayGraph.Masks7.witnesses135,
      ReplayGraph.Masks7.witnesses136, ReplayGraph.Masks7.witnesses137,
      ReplayGraph.Masks7.witnesses138, ReplayGraph.Masks7.witnesses139,
      ReplayGraph.Masks7.witnesses140, ReplayGraph.Masks7.witnesses141,
      ReplayGraph.Masks7.witnesses142, ReplayGraph.Masks7.witnesses143,
      ReplayGraph.Masks7.witnesses144, ReplayGraph.Masks7.witnesses145,
      ReplayGraph.Masks7.witnesses146, ReplayGraph.Masks7.witnesses147,
      ReplayGraph.Masks7.witnesses148, ReplayGraph.Masks7.witnesses149,
      ReplayGraph.Masks7.witnesses150, ReplayGraph.Masks7.witnesses151,
      ReplayGraph.Masks7.witnesses152, ReplayGraph.Masks7.witnesses153,
      ReplayGraph.Masks7.witnesses154, ReplayGraph.Masks7.witnesses155] := by
  unfold ReplayGraph.Masks7.oldParts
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
  refine List.Forall₂.cons headCheck17 ?_
  refine List.Forall₂.cons headCheck18 ?_
  refine List.Forall₂.cons headCheck19 ?_
  refine List.Forall₂.cons headCheck20 ?_
  refine List.Forall₂.cons headCheck21 ?_
  refine List.Forall₂.cons headCheck22 ?_
  refine List.Forall₂.cons headCheck23 ?_
  refine List.Forall₂.cons headCheck24 ?_
  refine List.Forall₂.cons headCheck25 ?_
  refine List.Forall₂.cons headCheck26 ?_
  refine List.Forall₂.cons headCheck27 ?_
  refine List.Forall₂.cons headCheck28 ?_
  refine List.Forall₂.cons headCheck29 ?_
  refine List.Forall₂.cons headCheck30 ?_
  refine List.Forall₂.cons headCheck31 ?_
  refine List.Forall₂.cons headCheck32 ?_
  refine List.Forall₂.cons headCheck33 ?_
  refine List.Forall₂.cons headCheck34 ?_
  refine List.Forall₂.cons headCheck35 ?_
  refine List.Forall₂.cons headCheck36 ?_
  refine List.Forall₂.cons headCheck37 ?_
  refine List.Forall₂.cons headCheck38 ?_
  refine List.Forall₂.cons headCheck39 ?_
  refine List.Forall₂.cons headCheck40 ?_
  refine List.Forall₂.cons headCheck41 ?_
  refine List.Forall₂.cons headCheck42 ?_
  refine List.Forall₂.cons headCheck43 ?_
  refine List.Forall₂.cons headCheck44 ?_
  refine List.Forall₂.cons headCheck45 ?_
  refine List.Forall₂.cons headCheck46 ?_
  refine List.Forall₂.cons headCheck47 ?_
  refine List.Forall₂.cons headCheck48 ?_
  refine List.Forall₂.cons headCheck49 ?_
  refine List.Forall₂.cons headCheck50 ?_
  refine List.Forall₂.cons headCheck51 ?_
  refine List.Forall₂.cons headCheck52 ?_
  refine List.Forall₂.cons headCheck53 ?_
  refine List.Forall₂.cons headCheck54 ?_
  refine List.Forall₂.cons headCheck55 ?_
  refine List.Forall₂.cons headCheck56 ?_
  refine List.Forall₂.cons headCheck57 ?_
  refine List.Forall₂.cons headCheck58 ?_
  refine List.Forall₂.cons headCheck59 ?_
  refine List.Forall₂.cons headCheck60 ?_
  refine List.Forall₂.cons headCheck61 ?_
  refine List.Forall₂.cons headCheck62 ?_
  refine List.Forall₂.cons headCheck63 ?_
  refine List.Forall₂.cons headCheck64 ?_
  refine List.Forall₂.cons headCheck65 ?_
  refine List.Forall₂.cons headCheck66 ?_
  refine List.Forall₂.cons headCheck67 ?_
  refine List.Forall₂.cons headCheck68 ?_
  refine List.Forall₂.cons headCheck69 ?_
  refine List.Forall₂.cons headCheck70 ?_
  refine List.Forall₂.cons headCheck71 ?_
  refine List.Forall₂.cons headCheck72 ?_
  refine List.Forall₂.cons headCheck73 ?_
  refine List.Forall₂.cons headCheck74 ?_
  refine List.Forall₂.cons headCheck75 ?_
  refine List.Forall₂.cons headCheck76 ?_
  refine List.Forall₂.cons headCheck77 ?_
  refine List.Forall₂.cons headCheck78 ?_
  refine List.Forall₂.cons headCheck79 ?_
  refine List.Forall₂.cons headCheck80 ?_
  refine List.Forall₂.cons headCheck81 ?_
  refine List.Forall₂.cons headCheck82 ?_
  refine List.Forall₂.cons headCheck83 ?_
  refine List.Forall₂.cons headCheck84 ?_
  refine List.Forall₂.cons headCheck85 ?_
  refine List.Forall₂.cons headCheck86 ?_
  refine List.Forall₂.cons headCheck87 ?_
  refine List.Forall₂.cons headCheck88 ?_
  refine List.Forall₂.cons headCheck89 ?_
  refine List.Forall₂.cons headCheck90 ?_
  refine List.Forall₂.cons headCheck91 ?_
  refine List.Forall₂.cons headCheck92 ?_
  refine List.Forall₂.cons headCheck93 ?_
  refine List.Forall₂.cons headCheck94 ?_
  refine List.Forall₂.cons headCheck95 ?_
  refine List.Forall₂.cons headCheck96 ?_
  refine List.Forall₂.cons headCheck97 ?_
  refine List.Forall₂.cons headCheck98 ?_
  refine List.Forall₂.cons headCheck99 ?_
  refine List.Forall₂.cons headCheck100 ?_
  refine List.Forall₂.cons headCheck101 ?_
  refine List.Forall₂.cons headCheck102 ?_
  refine List.Forall₂.cons headCheck103 ?_
  refine List.Forall₂.cons headCheck104 ?_
  refine List.Forall₂.cons headCheck105 ?_
  refine List.Forall₂.cons headCheck106 ?_
  refine List.Forall₂.cons headCheck107 ?_
  refine List.Forall₂.cons headCheck108 ?_
  refine List.Forall₂.cons headCheck109 ?_
  refine List.Forall₂.cons headCheck110 ?_
  refine List.Forall₂.cons headCheck111 ?_
  refine List.Forall₂.cons headCheck112 ?_
  refine List.Forall₂.cons headCheck113 ?_
  refine List.Forall₂.cons headCheck114 ?_
  refine List.Forall₂.cons headCheck115 ?_
  refine List.Forall₂.cons headCheck116 ?_
  refine List.Forall₂.cons headCheck117 ?_
  refine List.Forall₂.cons headCheck118 ?_
  refine List.Forall₂.cons headCheck119 ?_
  refine List.Forall₂.cons headCheck120 ?_
  refine List.Forall₂.cons headCheck121 ?_
  refine List.Forall₂.cons headCheck122 ?_
  refine List.Forall₂.cons headCheck123 ?_
  refine List.Forall₂.cons headCheck124 ?_
  refine List.Forall₂.cons headCheck125 ?_
  refine List.Forall₂.cons headCheck126 ?_
  refine List.Forall₂.cons headCheck127 ?_
  refine List.Forall₂.cons headCheck128 ?_
  refine List.Forall₂.cons headCheck129 ?_
  refine List.Forall₂.cons headCheck130 ?_
  refine List.Forall₂.cons headCheck131 ?_
  refine List.Forall₂.cons headCheck132 ?_
  refine List.Forall₂.cons headCheck133 ?_
  refine List.Forall₂.cons headCheck134 ?_
  refine List.Forall₂.cons headCheck135 ?_
  refine List.Forall₂.cons headCheck136 ?_
  refine List.Forall₂.cons headCheck137 ?_
  refine List.Forall₂.cons headCheck138 ?_
  refine List.Forall₂.cons headCheck139 ?_
  refine List.Forall₂.cons headCheck140 ?_
  refine List.Forall₂.cons headCheck141 ?_
  refine List.Forall₂.cons headCheck142 ?_
  refine List.Forall₂.cons headCheck143 ?_
  refine List.Forall₂.cons headCheck144 ?_
  refine List.Forall₂.cons headCheck145 ?_
  refine List.Forall₂.cons headCheck146 ?_
  refine List.Forall₂.cons headCheck147 ?_
  refine List.Forall₂.cons headCheck148 ?_
  refine List.Forall₂.cons headCheck149 ?_
  refine List.Forall₂.cons headCheck150 ?_
  refine List.Forall₂.cons headCheck151 ?_
  refine List.Forall₂.cons headCheck152 ?_
  refine List.Forall₂.cons headCheck153 ?_
  refine List.Forall₂.cons headCheck154 ?_
  refine List.Forall₂.cons headCheck155 ?_
  exact List.Forall₂.nil

theorem minimum : ∀ m ∈ ReplayGraph.Masks7.masks.toList, ∀ p, m ≤ permuteMask m p := by
  apply minimumMasks_of_headWitnesses (n := 4) (by decide) _ ReplayGraph.Masks7.masks _ _ _
    ReplayGraph.Masks6.cover Minimum6.minimum
    (fingerprintDistinct_sound _ _ catalogueFingerprint allDistinct) ReplayGraph.Masks7.checks
      allHeadBounds
  rw [← extensionMasks_flatten, ReplayGraph.Masks7.oldParts_eq]

end EN.Certificate.ReplayMin.Minimum7
