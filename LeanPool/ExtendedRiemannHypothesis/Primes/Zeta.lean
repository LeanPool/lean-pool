/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Primes.Hecke
public import LeanPool.ExtendedRiemannHypothesis.Zeta.Trivial
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Thesis.LTheory

/-!
# The degree-one prime series for Dedekind zeta
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open OAI.NumberTheory.Transcendence Arith

/-- For every continuation, the prime series counting degree-one places
gives the (negative) orders in the half-plane as residues. -/
public theorem zeta_hasResidues {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}
    (hg : IsContinuation K g) :
    HasResidues (fun p => ((Arith.Prime.PIT.ones K p).card : ℂ) * dLog p)
      (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ)) := by
  have := Thesis.assemblyStepLTheory.{0}
  rw [hg.meromorphicZeta_eq_L]
  simpa [PeriodRelations.Frobenius.CharacterSums.weight] using hecke_hasResidues (1 : CFT.Hecke K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
