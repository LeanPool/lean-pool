/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange126232552450Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange126769423362Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange127306294274Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange127843165186Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange128380036098Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange128916907010Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange129453777922Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange129990648834Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange130527519746Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange131064390658Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange131601261570Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange132138132482Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange132675003394Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange133211874306Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange133748745218Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange134285616130Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange134822487042Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange135359357954Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange135896228866Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange136433099778Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange136969970690Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange137506841602Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange138043712514Interval

/-! # ProductExtension126232552448To138580583424

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductExtension126232552448To138580583424
theorem covered : SmallGoldbach.Covered 126232552450 138580583426 := (SmallGoldbach.join
  (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
  SmallGoldbach.ProductRange126232552450.covered SmallGoldbach.ProductRange126769423362.covered)
  (SmallGoldbach.join SmallGoldbach.ProductRange127306294274.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange127843165186.covered SmallGoldbach.ProductRange128380036098.covered)))
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange128916907010.covered
  (SmallGoldbach.join SmallGoldbach.ProductRange129453777922.covered
  SmallGoldbach.ProductRange129990648834.covered)) (SmallGoldbach.join
  SmallGoldbach.ProductRange130527519746.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange131064390658.covered
  SmallGoldbach.ProductRange131601261570.covered)))) (SmallGoldbach.join (SmallGoldbach.join
  (SmallGoldbach.join SmallGoldbach.ProductRange132138132482.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange132675003394.covered SmallGoldbach.ProductRange133211874306.covered))
  (SmallGoldbach.join SmallGoldbach.ProductRange133748745218.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange134285616130.covered SmallGoldbach.ProductRange134822487042.covered)))
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange135359357954.covered
  (SmallGoldbach.join SmallGoldbach.ProductRange135896228866.covered
  SmallGoldbach.ProductRange136433099778.covered)) (SmallGoldbach.join
  SmallGoldbach.ProductRange136969970690.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange137506841602.covered
  SmallGoldbach.ProductRange138043712514.covered)))))
end SmallGoldbach.ProductExtension126232552448To138580583424
