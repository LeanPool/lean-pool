/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges
import LeanPool.BealConjecture.Pair.Verification.Exponent4
import LeanPool.BealConjecture.Pair.Verification.Exponent5
import LeanPool.BealConjecture.Pair.Verification.Exponent7
import LeanPool.BealConjecture.Pair.Verification.Exponent11
import LeanPool.BealConjecture.Pair.Verification.Exponent13
import LeanPool.BealConjecture.Pair.Verification.Exponent17
import LeanPool.BealConjecture.Pair.Verification.Exponent19
import LeanPool.BealConjecture.Pair.Verification.Exponent23
import LeanPool.BealConjecture.Pair.Verification.Exponent29
import LeanPool.BealConjecture.Pair.Verification.Exponent31
import LeanPool.BealConjecture.Pair.Verification.Exponent37
import LeanPool.BealConjecture.Pair.Verification.Exponent41
import LeanPool.BealConjecture.Pair.Verification.Exponent43
import LeanPool.BealConjecture.Pair.Verification.Exponent47
import LeanPool.BealConjecture.Pair.Verification.Exponent53
import LeanPool.BealConjecture.Pair.Verification.Exponent59
import LeanPool.BealConjecture.Pair.Verification.Exponent61
import LeanPool.BealConjecture.Pair.Verification.Exponent67
import LeanPool.BealConjecture.Pair.Verification.Exponent71
import LeanPool.BealConjecture.Pair.Verification.Exponent73
import LeanPool.BealConjecture.Pair.Verification.ExponentThree
import LeanPool.BealConjecture.Pair.Verification.Wheel

/-! # Kernel replay of the pair sieve -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-- Every direct-sieve and wheel job returns the required certificate. -/
public theorem verified : Run :=
  ⟨⟨verify4,
    verify5,
    verify7,
    verify11,
    verify13,
    verify17,
    verify19,
    verify23,
    verify29,
    verify31,
    verify37,
    verify41,
    verify43,
    verify47,
    verify53,
    verify59,
    verify61,
    verify67,
    verify71,
    verify73,
    True.intro⟩,
    verifyThree, verifyThreeFive, verifyWheel⟩

end OAI.NumberTheory.Beal.Pair.Ranges
