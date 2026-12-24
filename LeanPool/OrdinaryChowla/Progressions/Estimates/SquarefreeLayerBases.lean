/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.RankQuotientHeightBudget

/-! # Squarefree Layer Bases -/

@[expose] public section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module
open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)
  {κ : SquarefreeIndex ι → Type*} [∀ a, Fintype (κ a)]
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer π a))

/-- Basis of the supported squarefree subspace reindexed by a finite ordinal. -/
noncomputable def squarefreeSupportedFinBasis (P : SquarefreeIndex ι → Prop) :
    Basis (Fin (finrank ℚ
      ((squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap))) ℚ
      ((squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap) := by
  classical
  exact (F.squarefreeSupportedBasis π b P).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis (F.squarefreeSupportedBasis π b P)).symm)

theorem squarefreeSupportedFinBasis_height (P : SquarefreeIndex ι → Prop) (j k) :
    RationalHeightLE ((F.squarefreeBasis π b).repr (F.squarefreeSupportedFinBasis π b P j).val
      k) 1 := by
  classical
  unfold squarefreeSupportedFinBasis
  rw [Basis.reindex_apply, F.squarefreeSupportedBasis_coe]
  exact basis_repr_height_one _ _ _

/-- Basis of squarefree monomials with block degrees at least `c`. -/
noncomputable def squarefreeMultidegreeBasis (c : ι → ℕ) :
    Basis (Fin (finrank ℚ (F.squarefreeMultidegreeLayer π c))) ℚ
      (F.squarefreeMultidegreeLayer π c) :=
  F.squarefreeSupportedFinBasis π b (fun a => c ≤ fun i => a.val i)

theorem squarefreeMultidegreeBasis_height (c : ι → ℕ) (j k) :
    RationalHeightLE ((F.squarefreeBasis π b).repr (F.squarefreeMultidegreeBasis π b c j).val k)
      1 :=
  F.squarefreeSupportedFinBasis_height π b _ j k

/-- Basis of the squarefree layer of total degree at least `n`. -/
noncomputable def squarefreeDegreeBasis (n : ℕ) :
    Basis (Fin (finrank ℚ (F.squarefreeDegreeLayer π n))) ℚ (F.squarefreeDegreeLayer π n) :=
  F.squarefreeSupportedFinBasis π b (fun a => n ≤ ∑ i, a.val i)

theorem squarefreeDegreeBasis_height (n : ℕ) (j k) :
    RationalHeightLE ((F.squarefreeBasis π b).repr (F.squarefreeDegreeBasis π b n j).val k) 1 :=
  F.squarefreeSupportedFinBasis_height π b _ j k

end Erdos3.MultidegreeLieFiltration

end

end OAI
