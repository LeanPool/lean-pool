/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Edwards.Search

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

public section

namespace OAI.NumberTheory.Beal.Edwards.Search


theorem zero_verified : loop 300 (fun i => zeroCase (i+1)) = true := by decide +kernel

theorem nonzero_verified : loop 768 (fun i => nonzeroCase (i+1)) = true := by decide +kernel

end OAI.NumberTheory.Beal.Edwards.Search
