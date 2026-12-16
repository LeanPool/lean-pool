/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Effective.Fold.Network
import LeanPool.ABCConjecture.Effective.Fold.NetworkConstruction
import LeanPool.ABCConjecture.Effective.Fold.CongruenceBridge
import LeanPool.ABCConjecture.Effective.Fold.ElementaryMove
import LeanPool.ABCConjecture.Effective.Fold.BoxExpansion
import LeanPool.ABCConjecture.Effective.Bounds
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Scl

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

/-- Transport for a target and congruent replacements. -/
public theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    (by scl only [p.bounds, r.bounds]) (by scl only [p.bounds, r.bounds])
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.Effective.Fold
