/-
Copyright (c) 2021 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/
-- Modified for Lean Pool integration.
module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Basis Choice

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.BasisChoice
open Set Algebra
variable {ι : Type*} (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : ι → A}

variable {R} in
theorem basis_superset {s : Set A}
    (hs : AlgebraicIndepOn R id s) :
    ∃ t, s ⊆ t ∧ IsTranscendenceBasis R ((↑) : t → A) := by
  simpa [← isTranscendenceBasis_iff_maximal]
    using exists_maximal_algebraicIndependent s _ (subset_univ _) hs

variable (A)
theorem any_basis [FaithfulSMul R A] :
    ∃ s : Set A, IsTranscendenceBasis R ((↑) : s → A) := by
  simpa using basis_superset
    ((algebraicIndependent_empty_iff R A).mpr (FaithfulSMul.algebraMap_injective R A))

variable {R A}

theorem algebraic [Nontrivial R] (hx : IsTranscendenceBasis R x) :
    Algebra.IsAlgebraic (adjoin R (range x)) A := by
  constructor
  intro a
  rw [← not_iff_comm.1 (hx.1.option_iff_transcendental _).symm]
  intro ai
  have h₁ : range x ⊆ range fun o : Option ι => o.elim a x := by
    rintro x ⟨y, rfl⟩
    exact ⟨some y, rfl⟩
  have h₂ : range x ≠ range fun o : Option ι => o.elim a x := by
    intro h
    have : a ∈ range x := by
      rw [h]
      exact ⟨none, rfl⟩
    rcases this with ⟨b, rfl⟩
    have : some b = none := ai.injective rfl
    simpa
  exact h₂ (hx.2 (Set.range fun o : Option ι => o.elim a x)
    ((algebraicIndependent_subtype_range ai.injective).2 ai) h₁)

end C179Ax.BasisChoice
