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

theorem w924 : walk 14430596192874 1847814 561838 561508 4908091337980570 4907900249904030 2000 =
  some (562453, 562114, 4908423983886812, 4908228026853032) := by
  decide +kernel

theorem c924 : Small.chkStep 14430596192874 1000000000000 1 (1847814 + 2000 + 1) = true := by
  decide +kernel

theorem w925 : walk 14431676798010 1849814 562453 562114 4908423983886812 4908228026853032 2000 =
  some (563077, 562708, 4908761135576456, 4908548963336367) := by
  decide +kernel

theorem c925 : Small.chkStep 14431676798010 1000000000000 1 (1849814 + 2000 + 1) = true := by
  decide +kernel

theorem w926 : walk 14432756236699 1851814 563077 562708 4908761135576456 4908548963336367 2000 =
  some (563676, 563322, 4909084426901587, 4908880350783886) := by
  decide +kernel

theorem c926 : Small.chkStep 14432756236699 1000000000000 1 (1851814 + 2000 + 1) = true := by
  decide +kernel

theorem w927 : walk 14433834511456 1853814 563676 563322 4909084426901587 4908880350783886 2000 =
  some (564240, 563976, 4909388503158114, 4909232943431641) := by
  decide +kernel

theorem c927 : Small.chkStep 14433834511456 1000000000000 1 (1853814 + 2000 + 1) = true := by
  decide +kernel

theorem w928 : walk 14434911624789 1855814 564240 563976 4909388503158114 4909232943431641 2000 =
  some (564827, 564608, 4909704636367833, 4909573311520739) := by
  decide +kernel

theorem c928 : Small.chkStep 14434911624789 1000000000000 1 (1855814 + 2000 + 1) = true := by
  decide +kernel

theorem w929 : walk 14435987579197 1857814 564827 564608 4909704636367833 4909573311520739 2000 =
  some (565413, 565237, 4910019889984988, 4909911700425438) := by
  decide +kernel

theorem c929 : Small.chkStep 14435987579197 1000000000000 1 (1857814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
