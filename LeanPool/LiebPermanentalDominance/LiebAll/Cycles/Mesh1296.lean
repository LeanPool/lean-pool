/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Strips

/-! # Mesh certificate for the order range starting at 1296 -/

public section

namespace LiebAll.Cycles.Mesh

/-- The moment and width constants for the infinite comparison tier starting at order 1296. -/
@[expose] def tier1296 : Tier := ⟨1296, 2680, 7182400, 1080000, 1420, 1350000⟩

/-- The verified mesh strips for the tier starting at order 1296. -/
@[expose] def strips1296 : List Strip :=
  [⟨5, 21, 10476, 40, 35, 125074, .base⟩,
   ⟨21, 44, 5000, 40, 70, 242722, .base⟩,
   ⟨44, 65, 3384, 40, 105, 354479, .base⟩,
   ⟨65, 80, 2750, 40, 130, 431385, .base⟩,
   ⟨80, 93, 2365, 40, 145, 476780, .low⟩,
   ⟨93, 105, 2095, 40, 160, 520151, .low⟩,
   ⟨105, 115, 1913, 40, 175, 558630, .low⟩,
   ⟨115, 125, 1760, 40, 190, 593533, .mid⟩,
   ⟨125, 134, 1641, 40, 200, 615113, .mid⟩,
   ⟨134, 142, 1549, 40, 210, 635755, .mid⟩,
   ⟨142, 148, 1486, 40, 220, 655240, .mid⟩,
   ⟨148, 154, 1428, 40, 230, 674366, .mid⟩,
   ⟨154, 159, 1383, 40, 235, 683627, .mid⟩,
   ⟨159, 163, 1349, 40, 240, 692679, .mid⟩,
   ⟨163, 166, 1325, 40, 245, 701482, .mid⟩,
   ⟨166, 169, 1301, 40, 245, 700191, .mid⟩,
   ⟨169, 173, 1296, 40, 255, 719048, .mid⟩,
   ⟨173, 178, 1296, 40, 260, 727373, .mid⟩,
   ⟨178, 185, 1296, 40, 265, 735675, .mid⟩,
   ⟨185, 194, 1296, 40, 275, 752056, .mid⟩,
   ⟨194, 207, 1296, 40, 285, 768499, .mid⟩,
   ⟨207, 224, 1296, 40, 305, 799700, .mid⟩,
   ⟨224, 248, 1296, 40, 325, 830260, .mid⟩,
   ⟨248, 281, 1296, 40, 355, 875241, .mid⟩,
   ⟨281, 325, 1296, 40, 400, 940178, .mid⟩,
   ⟨325, 382, 1296, 40, 450, 1013566, .mid⟩,
   ⟨382, 451, 1296, 40, 510, 1102417, .mid⟩,
   ⟨451, 530, 1296, 40, 585, 1218634, .high⟩,
   ⟨530, 613, 1296, 40, 655, 1336624, .high⟩,
   ⟨613, 873, 1296, 40, 1000, 0, .high⟩,
   ⟨873, 1000, 1296, 40, 2000, 0, .high⟩]

theorem checked1296 : check tier1296 5 strips1296 = true := by decide +kernel

end LiebAll.Cycles.Mesh
