/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Data.Nat.Prime.Defs

public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Supply the characteristic parameter, as in RankCircuits.Place. -/
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

end OAI.NumberTheory.BSD.RADCOM
