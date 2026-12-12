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

theorem w406 : walk 13609488347191 811814 246728 246794 4657953437723953 4658018291580304 2000 =
  some (247331, 247410, 4658695296997718, 4658776158586714) := by
  decide +kernel

theorem c406 : Small.chkStep 13609488347191 1000000000000 1 (811814 + 2000 + 1) = true := by
  decide +kernel

theorem w407 : walk 13611942893320 813814 247331 247410 4658695296997718 4658776158586714 2000 =
  some (247936, 248020, 4659437794135232, 4659524802400815) := by
  decide +kernel

theorem c407 : Small.chkStep 13611942893320 1000000000000 1 (813814 + 2000 + 1) = true := by
  decide +kernel

theorem w408 : walk 13614391429402 815814 247936 248020 4659437794135232 4659524802400815 2000 =
  some (248527, 248645, 4660161342755077, 4660289970094019) := by
  decide +kernel

theorem c408 : Small.chkStep 13614391429402 1000000000000 1 (815814 + 2000 + 1) = true := by
  decide +kernel

theorem w409 : walk 13616833984795 817814 248527 248645 4660161342755077 4660289970094019 2000 =
  some (249141, 249245, 4660911224753251, 4661022720152910) := by
  decide +kernel

theorem c409 : Small.chkStep 13616833984795 1000000000000 1 (817814 + 2000 + 1) = true := by
  decide +kernel

theorem w410 : walk 13619270588646 819814 249141 249245 4660911224753251 4661022720152910 2000 =
  some (249728, 249875, 4661626371006555, 4661790250404141) := by
  decide +kernel

theorem c410 : Small.chkStep 13619270588646 1000000000000 1 (819814 + 2000 + 1) = true := by
  decide +kernel

theorem w411 : walk 13621701269886 821814 249728 249875 4661626371006555 4661790250404141 2000 =
  some (250321, 250496, 4662347071460110, 4662544973106636) := by
  decide +kernel

theorem c411 : Small.chkStep 13621701269886 1000000000000 1 (821814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
