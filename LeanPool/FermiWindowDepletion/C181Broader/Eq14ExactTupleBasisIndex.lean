/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Eq14 Exact Tuple Basis Index -/

public section
noncomputable section
open Set Submodule
open scoped BigOperators InnerProductSpace

namespace C181Broader

/-- Reindex a complete Hilbert basis by a genuine equivalence without
deduplicating equal eigenvalues or taking a finite subspace. -/
theorem eq14_hilbert_basis_reindex_exact {I J E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis I ℂ E) (e : J ≃ I) :
    ∃ c : HilbertBasis J ℂ E, ∀ j, c j = b (e j) := by
  let v (j : J) : E := b (e j)
  have hOrth : Orthonormal ℂ v := b.orthonormal.comp (⇑e) e.injective
  have hRange : Set.range v = Set.range (⇑b : I → E) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨e.symm i, ?_⟩
      change b (e (e.symm i)) = b i
      rw [e.apply_symm_apply]
  have hDense : ⊤ ≤ (span ℂ (Set.range v)).topologicalClosure := by
    rw [hRange, b.dense_span]
  exact ⟨HilbertBasis.mk hOrth hDense, fun j => congrFun (HilbertBasis.coe_mk hOrth hDense) j⟩

/-- The one-factor tuple index reduces to the original occupation. -/
theorem eq14_tuple_occupation_one {I : Type*} (ell : I → ℝ) (p : Fin 1 → I) :
    (∏ k : Fin 1, ell (p k)) = ell (Equiv.funUnique (Fin 1) I p) :=
  Fin.prod_univ_one (fun k => ell (p k))

/-- Splitting off the last factor preserves the exact indexed product.
The indices are functions Fin(n+1) → I, including ties with multiplicity. -/
theorem eq14_tuple_occupation_succ {I : Type*} (ell : I → ℝ) (n : ℕ)
    (p : Fin (n + 1) → I) :
    (∏ k : Fin n, ell ((Fin.succFunEquiv I n p).1 k)) * ell ((Fin.succFunEquiv I n p).2) =
      ∏ k : Fin (n + 1), ell (p k) :=
  (Fin.prod_univ_castSucc (fun k => ell (p k))).symm

end C181Broader
