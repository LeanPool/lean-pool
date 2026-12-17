/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Strips

/-! # Mesh certificate for the order range starting at 2401 -/

public section

namespace LiebAll.Cycles.Mesh

/-- The moment and width constants for the infinite comparison tier starting at order 2401. -/
@[expose] def tier2401 : Tier := ⟨2401, 3080, 9486400, 1300000, 1580, 1460000⟩

/-- The verified mesh strips for the tier starting at order 2401. -/
@[expose] def strips2401 : List Strip :=
  [⟨5, 18, 12222, 40, 30, 139306, .base⟩,
   ⟨18, 36, 6111, 40, 60, 266632, .base⟩,
   ⟨36, 52, 4230, 40, 85, 366215, .base⟩,
   ⟨52, 63, 3492, 40, 100, 422876, .base⟩,
   ⟨63, 70, 3142, 40, 110, 459579, .base⟩,
   ⟨70, 75, 2933, 40, 120, 496310, .low⟩,
   ⟨75, 80, 2750, 40, 125, 514306, .low⟩,
   ⟨80, 84, 2619, 40, 130, 532184, .low⟩,
   ⟨84, 87, 2528, 40, 135, 549955, .low⟩,
   ⟨87, 90, 2444, 40, 140, 566878, .low⟩,
   ⟨90, 92, 2401, 40, 140, 566667, .low⟩,
   ⟨92, 95, 2401, 40, 145, 582926, .low⟩,
   ⟨95, 99, 2401, 40, 150, 598416, .low⟩,
   ⟨99, 104, 2401, 40, 155, 612695, .low⟩,
   ⟨104, 110, 2401, 40, 165, 640431, .low⟩,
   ⟨110, 119, 2401, 40, 175, 666124, .mid⟩,
   ⟨119, 132, 2401, 40, 185, 690099, .mid⟩,
   ⟨132, 150, 2401, 40, 205, 733876, .mid⟩,
   ⟨150, 176, 2401, 40, 230, 783668, .mid⟩,
   ⟨176, 215, 2401, 40, 270, 855034, .mid⟩,
   ⟨215, 273, 2401, 40, 330, 950997, .mid⟩,
   ⟨273, 356, 2401, 40, 405, 1064304, .mid⟩,
   ⟨356, 466, 2401, 40, 510, 1222170, .mid⟩,
   ⟨466, 595, 2401, 40, 630, 1417883, .high⟩,
   ⟨595, 921, 2401, 40, 1000, 0, .high⟩,
   ⟨921, 1000, 2401, 40, 2000, 0, .high⟩]

theorem checked2401 : check tier2401 5 strips2401 = true := by decide +kernel

end LiebAll.Cycles.Mesh
