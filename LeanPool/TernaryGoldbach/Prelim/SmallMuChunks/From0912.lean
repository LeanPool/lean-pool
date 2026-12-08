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

theorem w912 : walk 14417537021476 1823814 554565 554194 4904129706212963 4903915996309607 2000 =
  some (555147, 554820, 4904448639589998, 4904259048362039) := by
  decide +kernel

theorem c912 : Small.chkStep 14417537021476 1000000000000 1 (1823814 + 2000 + 1) = true := by
  decide +kernel

theorem w913 : walk 14418631823193 1825814 555147 554820 4904448639589998 4904259048362039 2000 =
  some (555734, 555445, 4904769960120332, 4904601178597861) := by
  decide +kernel

theorem c913 : Small.chkStep 14418631823193 1000000000000 1 (1825814 + 2000 + 1) = true := by
  decide +kernel

theorem w914 : walk 14419725427631 1827814 555734 555445 4904769960120332 4904601178597861 2000 =
  some (556345, 556053, 4905104059733191, 4904933631573671) := by
  decide +kernel

theorem c914 : Small.chkStep 14419725427631 1000000000000 1 (1827814 + 2000 + 1) = true := by
  decide +kernel

theorem w915 : walk 14420817837404 1829814 556345 556053 4905104059733191 4904933631573671 2000 =
  some (556944, 556673, 4905431238967689, 4905272277506637) := by
  decide +kernel

theorem c915 : Small.chkStep 14420817837404 1000000000000 1 (1829814 + 2000 + 1) = true := by
  decide +kernel

theorem w916 : walk 14421909055120 1831814 556944 556673 4905431238967689 4905272277506637 2000 =
  some (557542, 557296, 4905757516518848, 4905612187930122) := by
  decide +kernel

theorem c916 : Small.chkStep 14421909055120 1000000000000 1 (1831814 + 2000 + 1) = true := by
  decide +kernel

theorem w917 : walk 14422999083378 1833814 557542 557296 4905757516518848 4905612187930122 2000 =
  some (558146, 557905, 4906086705283575, 4905944101090541) := by
  decide +kernel

theorem c917 : Small.chkStep 14422999083378 1000000000000 1 (1833814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
