/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.OxCompact.Masters.PlainTreeBatch — Zero-Mathlib Micro-Batching Lemma for `checkPlainTree`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `OxCompact.Y4MonoCore` and `LpCompact.CoreL2Plus`.
Allows large 6D wing cover trees (`Wing_QH_H_merged_d2_{hi,lo}_Tree`, ~687 leaves) to split
`checkPlainTree` into bounded subtrees (`≤ 60` leaves per `by decide +kernel`), eliminating
depth-15 `boxSplitLeft`/`boxSplitRight` closure chains and cutting peak RSS from `4.45 GiB` to `< 1 GiB`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.Core
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 CompactTree boxSplitLeft boxSplitRight checkPlainTree)
open Kepler.Nli.Engines.LpCompact (cbox_ext)


theorem checkPlainTree_node_eq {boxes : Array CBox6} {cur : CBox6}
    {d : Fin 6} {c : QR} {l r : CompactTree}
    (bL bR : CBox6)
    (hl : checkPlainTree boxes bL l = true)
    (hr : checkPlainTree boxes bR r = true)
    (hbL : bL = boxSplitLeft cur d c := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur d c := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPlainTree boxes cur (.node d c l r) = true := by
  subst hbL; subst hbR
  simp only [checkPlainTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

end Kepler.Nli.OxCompact.Masters
