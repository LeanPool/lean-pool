/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.EdgeSamples
public import LeanPool.Hilbert16.Proof.Geometry.HostInterpolationBounds
public import LeanPool.Hilbert16.Algebra.Polynomial.FiniteZeroSet

/-! Exact source sampler identification, §2.3, lines 219–231. -/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Set SamplingData EdgeSampling

/-- The root finsets in the source family are exactly the rows supplied by G04. -/
theorem sourceRows_eq {s : ℕ} (S : Specification s) :
    (∀ i, rowRoots (APolynomial s) (SamplingData.d s i) = S.rowA i) ∧
    (∀ i, rowRoots (BPolynomial s) (SamplingData.e s i) = S.rowB i) := by
  constructor
  · intro i
    apply Polynomial.roots_toFinset_eq_of_zero_set
    intro x
    rw [(sourceSlice_eval _ _ _).1]
    exact S.rowA_iff i x
  · intro i
    apply Polynomial.roots_toFinset_eq_of_zero_set
    intro x
    rw [(sourceSlice_eval _ _ _).2]
    exact S.rowB_iff i x

end Hilbert16.HostSourceFamily
