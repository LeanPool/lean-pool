/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Strips

/-! # Mesh certificate for the order range starting at 6400 -/

public section

namespace LiebAll.Cycles.Mesh

/-- The moment and width constants for the infinite comparison tier starting at order 6400. -/
@[expose] def tier6400 : Tier := ⟨6400, 4076, 16613776, 1980000, 1960, 1720000⟩

/-- The verified mesh strips for the tier starting at order 6400. -/
@[expose] def strips6400 : List Strip :=
  [⟨5, 14, 15714, 40, 25, 194608, .base⟩,
   ⟨14, 24, 9166, 40, 40, 296899, .base⟩,
   ⟨24, 33, 6666, 40, 55, 391114, .base⟩,
   ⟨33, 42, 6400, 40, 65, 449927, .base⟩,
   ⟨42, 51, 6400, 40, 75, 506306, .base⟩,
   ⟨51, 60, 6400, 40, 85, 560198, .base⟩,
   ⟨60, 68, 6400, 40, 95, 612384, .base⟩,
   ⟨68, 78, 6400, 40, 105, 662673, .low⟩,
   ⟨78, 91, 6400, 40, 120, 734814, .low⟩,
   ⟨91, 108, 6400, 40, 140, 815287, .low⟩,
   ⟨108, 132, 6400, 40, 165, 895675, .mid⟩,
   ⟨132, 167, 6400, 40, 200, 986099, .mid⟩,
   ⟨167, 220, 6400, 40, 255, 1099807, .mid⟩,
   ⟨220, 300, 6400, 40, 330, 1230332, .mid⟩,
   ⟨300, 415, 6400, 40, 445, 1413506, .mid⟩,
   ⟨415, 562, 6400, 40, 585, 1643721, .high⟩,
   ⟨562, 879, 6400, 40, 1000, 0, .high⟩,
   ⟨879, 1000, 6400, 40, 2000, 0, .high⟩]

theorem checked6400 : check tier6400 5 strips6400 = true := by decide +kernel

end LiebAll.Cycles.Mesh
