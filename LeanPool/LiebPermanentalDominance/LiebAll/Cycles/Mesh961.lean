/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Strips

/-! # Mesh certificate for the order range starting at 961 -/

public section

namespace LiebAll.Cycles.Mesh

/-- The moment and width constants for the infinite comparison tier starting at order 961. -/
@[expose] def tier961 : Tier := ⟨961, 2500, 6250000, 980000, 1350, 1310000⟩

/-- The verified mesh strips for the tier starting at order 961. -/
@[expose] def strips961 : List Strip :=
  [⟨5, 22, 10000, 40, 35, 109959, .base⟩,
   ⟨22, 48, 4583, 40, 75, 229911, .base⟩,
   ⟨48, 72, 3055, 40, 115, 345039, .base⟩,
   ⟨72, 91, 2417, 40, 140, 415065, .low⟩,
   ⟨91, 109, 2018, 40, 165, 483235, .low⟩,
   ⟨109, 125, 1760, 40, 190, 542207, .mid⟩,
   ⟨125, 141, 1560, 40, 210, 583758, .mid⟩,
   ⟨141, 155, 1419, 40, 230, 621610, .mid⟩,
   ⟨155, 168, 1309, 40, 245, 648502, .mid⟩,
   ⟨168, 179, 1229, 40, 265, 682386, .mid⟩,
   ⟨179, 189, 1164, 40, 270, 690326, .mid⟩,
   ⟨189, 197, 1116, 40, 285, 714109, .mid⟩,
   ⟨197, 204, 1078, 40, 295, 729830, .mid⟩,
   ⟨204, 210, 1047, 40, 295, 730033, .mid⟩,
   ⟨210, 215, 1023, 40, 305, 745706, .mid⟩,
   ⟨215, 219, 1004, 40, 310, 753441, .mid⟩,
   ⟨219, 223, 986, 40, 310, 752832, .mid⟩,
   ⟨223, 226, 973, 40, 320, 768481, .mid⟩,
   ⟨226, 228, 964, 40, 320, 768621, .mid⟩,
   ⟨228, 231, 961, 40, 325, 775672, .mid⟩,
   ⟨231, 235, 961, 40, 325, 775672, .mid⟩,
   ⟨235, 240, 961, 40, 330, 783346, .mid⟩,
   ⟨240, 247, 961, 40, 340, 798092, .mid⟩,
   ⟨247, 256, 961, 40, 345, 805489, .mid⟩,
   ⟨256, 268, 961, 40, 355, 820018, .mid⟩,
   ⟨268, 283, 961, 40, 370, 841541, .mid⟩,
   ⟨283, 303, 961, 40, 390, 870419, .mid⟩,
   ⟨303, 329, 961, 40, 415, 904660, .mid⟩,
   ⟨329, 360, 961, 40, 440, 941883, .mid⟩,
   ⟨360, 398, 961, 40, 475, 992462, .mid⟩,
   ⟨398, 441, 961, 40, 515, 1051079, .mid⟩,
   ⟨441, 489, 961, 40, 555, 1111781, .high⟩,
   ⟨489, 542, 961, 40, 600, 1182688, .high⟩,
   ⟨542, 595, 961, 40, 650, 1266243, .high⟩,
   ⟨595, 751, 961, 40, 1000, 0, .high⟩,
   ⟨751, 993, 961, 40, 1000, 0, .high⟩,
   ⟨993, 1000, 961, 40, 2000, 0, .high⟩]

theorem checked961 : check tier961 5 strips961 = true := by decide +kernel

end LiebAll.Cycles.Mesh
