/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Comparison
public import LeanPool.OrdinaryChowla.LocalLift.Theorem

/-! # Product comparisons at every order and precision

The geometric comparison applies with the number of witness tracks
determined by the precision of separation. Only the dimension of the
original source factor enters the kernel bound. The same statement
therefore applies both to a fixed auxiliary accuracy and to the varying
accuracy of the walk.
-/

@[expose] public section
namespace Chowla.Minimax

theorem all_comparisons (s : ℕ) (q : ℝ) (hq : 0 ≤ q) : Comparisons s q :=
  comparisons LocalLift.comparison s q hq

end Chowla.Minimax
