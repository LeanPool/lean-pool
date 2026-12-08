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

theorem w_78 : walk 11226244 74074 5896615747444 5893426503484 1000 = some (5903186204361,
  5900265656405) := by decide +kernel

theorem u_78 : chkStep 11226244 (10 ^ 6) 1 75075 = true := by decide +kernel

theorem w_79 : walk 11239476 75074 5903186204361 5900265656405 1000 = some (5909962036890,
  5906721992846) := by decide +kernel

theorem u_79 : chkStep 11239476 (10 ^ 6) 1 76075 = true := by decide +kernel

theorem w_80 : walk 11252535 76074 5909962036890 5906721992846 1000 = some (5916779829389,
  5912963563115) := by decide +kernel

theorem u_80 : chkStep 11252535 (10 ^ 6) 1 77075 = true := by decide +kernel

theorem w_81 : walk 11265426 77074 5916779829389 5912963563115 1000 = some (5923084697016,
  5919549707470) := by decide +kernel

theorem u_81 : chkStep 11265426 (10 ^ 6) 1 78075 = true := by decide +kernel

theorem w_82 : walk 11278153 78074 5923084697016 5919549707470 1000 = some (5929677576686,
  5925683774319) := by decide +kernel

theorem u_82 : chkStep 11278153 (10 ^ 6) 1 79075 = true := by decide +kernel

theorem w_83 : walk 11290720 79074 5929677576686 5925683774319 1000 = some (5935521257715,
  5932407098070) := by decide +kernel

theorem u_83 : chkStep 11290720 (10 ^ 6) 1 80075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
