/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandCompactTools
public import LeanPool.HalflineCapacityBounds.C112BandSpectralJoin

/-! Orthonormal eigenfamilies of both signs for bounded band compression. -/

@[expose] public section

namespace C112

/-- The literal bounded-band backflow has arbitrarily many orthonormal modes
of each strict sign, as in C112 Appendix B.1. -/
theorem bandBackflow_modes {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∃ v : Fin n → BandL2 a b, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      ∀ i, 0 < c i ∧ bandBackflow a b (v i) = (c i : ℂ) • v i) ∧
    (∃ v : Fin n → BandL2 a b, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      ∀ i, c i < 0 ∧ bandBackflow a b (v i) = (c i : ℂ) • v i) := by
  have hs := bandBackflow_isSelfAdjoint a b
  have hc := bandBackflow_isCompactOperator a b
  exact bandBackflow_modes_of_compactParts hab (isCompactOperator_posPart hs hc)
    (isCompactOperator_posPart hs.neg hc.neg) n


end C112
