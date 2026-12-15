/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer0000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer0001
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer0125
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer0375
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer0625
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer0875
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer1125
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer1375
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer1625
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer1875
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer2125
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer2375
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer2625
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer2875
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer3125
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer3375
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer3625
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer3875
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer4125
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer4375
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer4625
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Outer4875
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk00000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk00500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk01000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk01500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk02000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk02500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk03000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk03500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk04000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk04500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk05000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk05500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk06000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk06500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk07000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk07500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk08000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk08500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk09000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk09500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk10000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk10500
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk11000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Walk11500

/-!
# Exact kernel checks for the quadratic-form tail

The checkpoints preserve the complete rounded Möbius state, including the
weight trie and denominators. The outer sum uses consecutive disjoint ranges
of the same certified terms.
-/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

private theorem tail_walk_join {first second k : ℕ} {s middle finish : SV}
    (left : walkV first k s = middle) (right : walkV second (k + first) middle = finish) :
    walkV (first + second) k s = finish := by
  rw [walkV_append, left, right]

private theorem sV_eq_checked : sV = state11814 := by
  unfold sV
  change walkV 11814 1 state00000 = state11814
  have checked00500 := tailReplay00000
  have checked01000 := tail_walk_join checked00500 tailReplay00500
  have checked01500 := tail_walk_join checked01000 tailReplay01000
  have checked02000 := tail_walk_join checked01500 tailReplay01500
  have checked02500 := tail_walk_join checked02000 tailReplay02000
  have checked03000 := tail_walk_join checked02500 tailReplay02500
  have checked03500 := tail_walk_join checked03000 tailReplay03000
  have checked04000 := tail_walk_join checked03500 tailReplay03500
  have checked04500 := tail_walk_join checked04000 tailReplay04000
  have checked05000 := tail_walk_join checked04500 tailReplay04500
  have checked05500 := tail_walk_join checked05000 tailReplay05000
  have checked06000 := tail_walk_join checked05500 tailReplay05500
  have checked06500 := tail_walk_join checked06000 tailReplay06000
  have checked07000 := tail_walk_join checked06500 tailReplay06500
  have checked07500 := tail_walk_join checked07000 tailReplay07000
  have checked08000 := tail_walk_join checked07500 tailReplay07500
  have checked08500 := tail_walk_join checked08000 tailReplay08000
  have checked09000 := tail_walk_join checked08500 tailReplay08500
  have checked09500 := tail_walk_join checked09000 tailReplay09000
  have checked10000 := tail_walk_join checked09500 tailReplay09500
  have checked10500 := tail_walk_join checked10000 tailReplay10000
  have checked11000 := tail_walk_join checked10500 tailReplay10500
  have checked11500 := tail_walk_join checked11000 tailReplay11000
  have checked11814 := tail_walk_join checked11500 tailReplay11500
  exact checked11814

open TernaryGoldbach.MinorArcs.T2K (Tr)

private theorem tail_outer_join {tree : Tr (ℕ × ℕ)} {denominators : List ℕ}
    {offset first second a b : ℕ} (left : outerCFrom tree denominators offset first = a)
    (right : outerCFrom tree denominators (offset + first) second = b) :
    outerCFrom tree denominators offset (first + second) = a + b := by
  rw [outerCFrom_append, left, right]

theorem tail_ok : (sV.Phi, outerC sV.tv sV.dl.reverse 5000) = (cP, Macc) := by
  rw [sV_eq_checked]
  refine Prod.ext rfl ?_
  change outerC state11814.tv state11814.dl.reverse 5000 = Macc
  rw [tailForwardDenominators_eq, outerC_eq_from]
  have checked0001 := tailOuter0000
  have checked0125 := tail_outer_join checked0001 tailOuter0001
  have checked0375 := tail_outer_join checked0125 tailOuter0125
  have checked0625 := tail_outer_join checked0375 tailOuter0375
  have checked0875 := tail_outer_join checked0625 tailOuter0625
  have checked1125 := tail_outer_join checked0875 tailOuter0875
  have checked1375 := tail_outer_join checked1125 tailOuter1125
  have checked1625 := tail_outer_join checked1375 tailOuter1375
  have checked1875 := tail_outer_join checked1625 tailOuter1625
  have checked2125 := tail_outer_join checked1875 tailOuter1875
  have checked2375 := tail_outer_join checked2125 tailOuter2125
  have checked2625 := tail_outer_join checked2375 tailOuter2375
  have checked2875 := tail_outer_join checked2625 tailOuter2625
  have checked3125 := tail_outer_join checked2875 tailOuter2875
  have checked3375 := tail_outer_join checked3125 tailOuter3125
  have checked3625 := tail_outer_join checked3375 tailOuter3375
  have checked3875 := tail_outer_join checked3625 tailOuter3625
  have checked4125 := tail_outer_join checked3875 tailOuter3875
  have checked4375 := tail_outer_join checked4125 tailOuter4125
  have checked4625 := tail_outer_join checked4375 tailOuter4375
  have checked4875 := tail_outer_join checked4625 tailOuter4625
  have checked5000 := tail_outer_join checked4875 tailOuter4875
  exact checked5000

end TernaryGoldbach.MinorArcs.G2TailNum
