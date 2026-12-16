/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ABCConjecture.Main
public import TauCeti.NumberTheory.AbcConjecture

/-! # The abc theorem in Tau Ceti's formulation -/

namespace LeanPool.ABCConjecture

/-- The finite-exception theorem proves Tau Ceti's integer abc conjecture. -/
public theorem tauCeti_abc : TauCeti.AbcConjecture := by
  have radical_eq (n : ℕ) :
      UniqueFactorizationMonoid.radical n = OAI.NumberTheory.ABC.radical n :=
    @Nat.radical_eq_prod_primeFactors n
  apply TauCeti.abcConjecture_iff_forall_finite.mpr
  simpa only [radical_eq] using OAI.NumberTheory.ABC.abc

end LeanPool.ABCConjecture
