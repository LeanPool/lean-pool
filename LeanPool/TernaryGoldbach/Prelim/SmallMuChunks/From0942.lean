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

theorem w942 : walk 14449870646986 1883814 572670 572569 4913896938558141 4913828773865717 2000 =
  some (573266, 573187, 4914213150366499, 4914156657650264) := by
  decide +kernel

theorem c942 : Small.chkStep 14449870646986 1000000000000 1 (1883814 + 2000 + 1) = true := by
  decide +kernel

theorem w943 : walk 14450930634418 1885814 573266 573187 4914213150366499 4914156657650264 2000 =
  some (573872, 573793, 4914534324409041, 4914477835031606) := by
  decide +kernel

theorem c943 : Small.chkStep 14450930634418 1000000000000 1 (1885814 + 2000 + 1) = true := by
  decide +kernel

theorem w944 : walk 14451989499467 1887814 573872 573793 4914534324409041 4914477835031606 2000 =
  some (574479, 574397, 4914855692625103, 4914797609558306) := by
  decide +kernel

theorem c944 : Small.chkStep 14451989499467 1000000000000 1 (1887814 + 2000 + 1) = true := by
  decide +kernel

theorem w945 : walk 14453047244506 1889814 574479 574397 4914855692625103 4914797609558306 2000 =
  some (575077, 575017, 4915171957559025, 4915125510961828) := by
  decide +kernel

theorem c945 : Small.chkStep 14453047244506 1000000000000 1 (1889814 + 2000 + 1) = true := by
  decide +kernel

theorem w946 : walk 14454103871903 1891814 575077 575017 4915171957559025 4915125510961828 2000 =
  some (575675, 575635, 4915487888392669, 4915452009474408) := by
  decide +kernel

theorem c946 : Small.chkStep 14454103871903 1000000000000 1 (1891814 + 2000 + 1) = true := by
  decide +kernel

theorem w947 : walk 14455159384017 1893814 575675 575635 4915487888392669 4915452009474408 2000 =
  some (576301, 576229, 4915818259453441, 4915765501595639) := by
  decide +kernel

theorem c947 : Small.chkStep 14455159384017 1000000000000 1 (1893814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
