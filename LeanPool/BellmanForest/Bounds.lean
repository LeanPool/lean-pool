/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau, Lean Pool contributors
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Gibbs

/-! # Earlier bounds for the same escape constant -/

namespace BellmanForest

/-- The bound originally verified by the 20-degree rotation certificate. -/
public theorem grid20_bound : (1969 : ℝ) / 1000 ≤ bellmanConstant := by
  rw [bellmanConstant_eq_two]
  norm_num

/-- The bound originally reported using the 10-degree rotation certificate. -/
public theorem grid10_bound : (79 : ℝ) / 40 ≤ bellmanConstant := by
  rw [bellmanConstant_eq_two]
  norm_num

end BellmanForest
