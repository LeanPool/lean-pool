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

theorem w430 : walk 13666795910213 859814 261301 261403 4675391590058475 4675504298945256 2000 =
  some (261904, 262020, 4676092087106841, 4676221065084794) := by
  decide +kernel

theorem c430 : Small.chkStep 13666795910213 1000000000000 1 (859814 + 2000 + 1) = true := by
  decide +kernel

theorem w431 : walk 13669113905259 861814 261904 262020 4676092087106841 4676221065084794 2000 =
  some (262506, 262634, 4676789777950553, 4676932714422769) := by
  decide +kernel

theorem c431 : Small.chkStep 13669113905259 1000000000000 1 (861814 + 2000 + 1) = true := by
  decide +kernel

theorem w432 : walk 13671426539628 863814 262506 262634 4676789777950553 4676932714422769 2000 =
  some (263115, 263245, 4677493977651540, 4677639213336326) := by
  decide +kernel

theorem c432 : Small.chkStep 13671426539628 1000000000000 1 (863814 + 2000 + 1) = true := by
  decide +kernel

theorem w433 : walk 13673733838057 865814 263115 263245 4677493977651540 4677639213336326 2000 =
  some (263723, 263848, 4678195390262437, 4678334870812515) := by
  decide +kernel

theorem c433 : Small.chkStep 13673733838057 1000000000000 1 (865814 + 2000 + 1) = true := by
  decide +kernel

theorem w434 : walk 13676035825112 867814 263723 263848 4678195390262437 4678334870812515 2000 =
  some (264319, 264466, 4678881381303580, 4679046184921859) := by
  decide +kernel

theorem c434 : Small.chkStep 13676035825112 1000000000000 1 (867814 + 2000 + 1) = true := by
  decide +kernel

theorem w435 : walk 13678332525191 869814 264319 264466 4678881381303580 4679046184921859 2000 =
  some (264965, 265035, 4679623216567259, 4679699593730195) := by
  decide +kernel

theorem c435 : Small.chkStep 13678332525191 1000000000000 1 (869814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
