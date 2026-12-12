/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Checker

/-!
# Kernel replay of a segment of the Liouville certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim.Small (chkStep)

theorem w_66 : walk 11052081 62074 5807050197565 5806255992421 1000 = some (5815217535194,
  5814069945116) := by decide +kernel

theorem u_66 : chkStep 11052081 (10 ^ 6) 1 63075 = true := by decide +kernel

theorem w_67 : walk 11067811 63074 5815217535194 5814069945116 1000 = some (5822971500530,
  5822045880723) := by decide +kernel

theorem u_67 : chkStep 11067811 (10 ^ 6) 1 64075 = true := by decide +kernel

theorem w_68 : walk 11083297 64074 5822971500530 5822045880723 1000 = some (5831441896136,
  5829061783156) := by decide +kernel

theorem u_68 : chkStep 11083297 (10 ^ 6) 1 65075 = true := by decide +kernel

theorem w_69 : walk 11098547 65074 5831441896136 5829061783156 1000 = some (5839050880724,
  5836702923974) := by decide +kernel

theorem u_69 : chkStep 11098547 (10 ^ 6) 1 66075 = true := by decide +kernel

theorem w_70 : walk 11113568 66074 5839050880724 5836702923974 1000 = some (5846968462380,
  5843806390460) := by decide +kernel

theorem u_70 : chkStep 11113568 (10 ^ 6) 1 67075 = true := by decide +kernel

theorem w_71 : walk 11128366 67074 5846968462380 5843806390460 1000 = some (5853983479599,
  5851590124485) := by decide +kernel

theorem u_71 : chkStep 11128366 (10 ^ 6) 1 68075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
