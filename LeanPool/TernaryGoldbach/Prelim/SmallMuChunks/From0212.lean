/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuWalk

/-!
# Kernel replay of a segment of the Möbius-sum certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem w212 : walk 12961760259870 423814 128890 128747 4460573960854791 4460235887351593 2000 =
  some (129489, 129363, 4461983946411604, 4461685997123730) := by
  decide +kernel

theorem c212 : Small.chkStep 12961760259870 1000000000000 1 (423814 + 2000 + 1) = true := by
  decide +kernel

theorem w213 : walk 12966446139401 425814 129489 129363 4461983946411604 4461685997123730 2000 =
  some (130093, 129977, 4463399167482623, 4463124468360505) := by
  decide +kernel

theorem c213 : Small.chkStep 12966446139401 1000000000000 1 (425814 + 2000 + 1) = true := by
  decide +kernel

theorem w214 : walk 12971110163838 427814 130093 129977 4463399167482623 4463124468360505 2000 =
  some (130673, 130609, 4464751751034522, 4464598266265342) := by
  decide +kernel

theorem c214 : Small.chkStep 12971110163838 1000000000000 1 (427814 + 2000 + 1) = true := by
  decide +kernel

theorem w215 : walk 12975752536100 429814 130673 130609 4464751751034522 4464598266265342 2000 =
  some (131274, 131226, 4466146795759669, 4466030423747810) := by
  decide +kernel

theorem c215 : Small.chkStep 12975752536100 1000000000000 1 (429814 + 2000 + 1) = true := by
  decide +kernel

theorem w216 : walk 12980373456294 431814 131274 131226 4466146795759669 4466030423747810 2000 =
  some (131848, 131871, 4467472979358721, 4467520683865114) := by
  decide +kernel

theorem c216 : Small.chkStep 12980373456294 1000000000000 1 (431814 + 2000 + 1) = true := by
  decide +kernel

theorem w217 : walk 12984973121764 433814 131848 131871 4467472979358721 4467520683865114 2000 =
  some (132434, 132491, 4468820770536633, 4468946505883687) := by
  decide +kernel

theorem c217 : Small.chkStep 12984973121764 1000000000000 1 (433814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
