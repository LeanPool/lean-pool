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

theorem w978 : walk 14487339614261 1955814 594360 594649 4925196123971246 4925331259537807 2000 =
  some (594981, 595246, 4925513473715837, 4925636349783133) := by
  decide +kernel

theorem c978 : Small.chkStep 14487339614261 1000000000000 1 (1955814 + 2000 + 1) = true := by
  decide +kernel

theorem w979 : walk 14488360639817 1957814 594981 595246 4925513473715837 4925636349783133 2000 =
  some (595573, 595871, 4925815702324472, 4925955414782296) := by
  decide +kernel

theorem c979 : Small.chkStep 14488360639817 1000000000000 1 (1957814 + 2000 + 1) = true := by
  decide +kernel

theorem w980 : walk 14489380623942 1959814 595573 595871 4925815702324472 4925955414782296 2000 =
  some (596180, 596474, 4926125262037449, 4926262945195635) := by
  decide +kernel

theorem c980 : Small.chkStep 14489380623942 1000000000000 1 (1959814 + 2000 + 1) = true := by
  decide +kernel

theorem w981 : walk 14490399568760 1961814 596180 596474 4926125262037449 4926262945195635 2000 =
  some (596785, 597088, 4926433492538287, 4926575761074832) := by
  decide +kernel

theorem c981 : Small.chkStep 14490399568760 1000000000000 1 (1961814 + 2000 + 1) = true := by
  decide +kernel

theorem w982 : walk 14491417476387 1963814 596785 597088 4926433492538287 4926575761074832 2000 =
  some (597403, 597684, 4926748028796358, 4926879094668375) := by
  decide +kernel

theorem c982 : Small.chkStep 14491417476387 1000000000000 1 (1963814 + 2000 + 1) = true := by
  decide +kernel

theorem w983 : walk 14492434348931 1965814 597403 597684 4926748028796358 4926879094668375 2000 =
  some (598009, 598291, 4927056142680176, 4927187714235123) := by
  decide +kernel

theorem c983 : Small.chkStep 14492434348931 1000000000000 1 (1965814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
