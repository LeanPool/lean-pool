/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool contributors for integration and the pinned toolchain. -/

module

public import LeanPool.AMESeven.Certificate
public import LeanPool.AMESeven.Data

/-! # Eight-level graph matrix and its first eighteen cut certificates -/

@[expose] public section

namespace AME7

/-- The binary table over `GF(8)`. -/
def table8 (i j : ℕ) : ℤ := ((table8Rows.getD i []).getD j 0 : ℤ)

/-- The kernel checks the first eighteen cuts of the graph state over the eight-level system. -/
theorem certs8_firstCuts_ok : (certs8.take 18).all (certOK 3 2 table8) = true := by
  decide +kernel

end AME7
