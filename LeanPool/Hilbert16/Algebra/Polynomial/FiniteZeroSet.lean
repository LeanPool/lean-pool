/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Polynomial.Roots

/-! Finite complete zero sets over infinite integral domains determine polynomial root finsets.
Elementary algebraic expansion used for source §2.3, lines 219–227. -/

@[expose] public section

namespace Polynomial

/-- A finite complete zero set identifies the root finset, including nonzeroness of the
polynomial: the zero polynomial cannot have a finite complete zero set over an infinite domain. -/
theorem roots_toFinset_eq_of_zero_set {K : Type*} [CommRing K] [IsDomain K]
    [Infinite K] [DecidableEq K]
    (P : Polynomial K) (R : Finset K)
    (h : ∀ x, x ∈ R ↔ P.eval x = 0) : P.roots.toFinset = R := by
  classical
  have hn : P ≠ 0 := by
    intro hz
    have hall : (Set.univ : Set K) ⊆ R := by
      intro x _
      exact (h x).mpr (by simp [hz])
    exact Set.infinite_univ ((R.finite_toSet).subset hall)
  ext x
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot, h]

end Polynomial
