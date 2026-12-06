/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Necessity
public import LeanPool.FiniteRingFermionSupport.C174Sufficiency
public import LeanPool.FiniteRingFermionSupport.C174CircleGram

/-!
# Same-support feasibility for finite-ring fermions

This is Theorem 1 of the C174 v0.3 manuscript. The four statements refer
to the same finite ring, modal occupation function and cyclic support bound.
-/

open C174Fourier C174CircleGram

@[expose] public section

namespace C174Headline

variable {N r : ℕ} [NeZero N]

/-- An exact arbitrary-jump stationarity witness, circle-wide nonnegative
trigonometric balance, normalized Gram feasibility, and a reversible
same-support linear bath are equivalent. -/
theorem same_support_feasibility (hr0 : 0 < r) (hr : r ≤ N) (f : Fin N → ℝ)
    (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1) :
    (ArbitraryStationary r f ↔ CircleFeasible (r := r) node f) ∧
    (CircleFeasible (r := r) node f ↔ GramFeasible r f) ∧
    (GramFeasible r f ↔ ReversibleLinearBath r f) := by
  have h23 : CircleFeasible (r := r) node f ↔ GramFeasible r f :=
    circle_feasible_iff_normalized_gram hr0 hr node node_injective norm_node f h1
  have h34 : GramFeasible r f ↔ ReversibleLinearBath r f :=
    ⟨reversibleLinearBath_of_gram hr h0 h1, fun h =>
      gram_of_arbitraryStationary hr f h0 h1 (arbitraryStationary_of_reversibleLinearBath h)⟩
  have h13 : ArbitraryStationary r f ↔ GramFeasible r f :=
    ⟨gram_of_arbitraryStationary hr f h0 h1, fun h =>
      arbitraryStationary_of_reversibleLinearBath (h34.mp h)⟩
  exact ⟨h13.trans h23.symm, h23, h34⟩

end C174Headline

end
