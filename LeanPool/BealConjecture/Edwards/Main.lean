/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.ReducedPowers
public import LeanPool.BealConjecture.Cyclic.DegreeSix
public import LeanPool.BealConjecture.Cyclic.DegreeTwelve

import LeanPool.BealConjecture.Edwards.Bridge
import LeanPool.BealConjecture.Edwards.Descent
import LeanPool.BealConjecture.Edwards.Sound

/-! # Edwards main estimates -/

namespace OAI.NumberTheory.Beal.Edwards

public theorem exclude345 (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) :
    Exclude 3 4 5 := by
  refine via_bad d6 d12 ?_
  intro z y bad
  obtain ⟨_,_,_,_,o⟩ := descent bad
  exact Search.impossible o

end OAI.NumberTheory.Beal.Edwards
