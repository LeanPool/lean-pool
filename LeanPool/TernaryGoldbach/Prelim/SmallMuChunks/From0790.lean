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

theorem w790 : walk 14274083480710 1579814 480244 480179 4860382240121054 4860350700199755 2000 =
  some (480865, 480773, 4860775074591883, 4860726455495045) := by
  decide +kernel

theorem c790 : Small.chkStep 14274083480710 1000000000000 1 (1579814 + 2000 + 1) = true := by
  decide +kernel

theorem w791 : walk 14275347052426 1581814 480865 480773 4860775074591883 4860726455495045 2000 =
  some (481465, 481393, 4861154150295651, 4861118158499369) := by
  decide +kernel

theorem c791 : Small.chkStep 14275347052426 1000000000000 1 (1581814 + 2000 + 1) = true := by
  decide +kernel

theorem w792 : walk 14276609029543 1583814 481465 481393 4861154150295651 4861118158499369 2000 =
  some (482074, 481994, 4861538420810777, 4861497383767778) := by
  decide +kernel

theorem c792 : Small.chkStep 14276609029543 1000000000000 1 (1583814 + 2000 + 1) = true := by
  decide +kernel

theorem w793 : walk 14277869416082 1585814 482074 481994 4861538420810777 4861497383767778 2000 =
  some (482701, 482582, 4861933549711812, 4861867939550333) := by
  decide +kernel

theorem c793 : Small.chkStep 14277869416082 1000000000000 1 (1585814 + 2000 + 1) = true := by
  decide +kernel

theorem w794 : walk 14279128216045 1587814 482701 482582 4861933549711812 4861867939550333 2000 =
  some (483313, 483187, 4862318752227601, 4862248717546916) := by
  decide +kernel

theorem c794 : Small.chkStep 14279128216045 1000000000000 1 (1587814 + 2000 + 1) = true := by
  decide +kernel

theorem w795 : walk 14280385433424 1589814 483313 483187 4862318752227601 4862248717546916 2000 =
  some (483949, 483764, 4862718544474171, 4862611428348876) := by
  decide +kernel

theorem c795 : Small.chkStep 14280385433424 1000000000000 1 (1589814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
