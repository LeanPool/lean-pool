/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

public import LeanPool.Collatz.KrasikovGen.Tables

/-! # Verify one range of the Krasikov inequalities -/

public section

namespace Collatz

theorem kgc9_15 : kallFrom (kgOk (kgTab KGC 21) (kgTab KGW 41) 19683 30 40) 32805 2187 = true := by
  decide +kernel

end Collatz
