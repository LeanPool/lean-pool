/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.GradedPieceRepresentative
public import LeanPool.OrdinaryChowla.Progressions.Estimates.ProjectedPointwiseCoefficient
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.CurrentBracketInductionStep

/-! # Homogeneous Graded Projection Frequency -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open Module

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem graded_image_frequency_zero
    (b : Basis ι K V) (ω : ι → ℕ) (c : Basis κ K W) (ν : κ → ℕ)
    (T : V →ₗ[K] W) (s : ℕ)
    (hT : ∀ x, T (basisGradeProjection b ω s x) = basisGradeProjection c ν s (T x))
    (U : Submodule K V) (hU : BasisGradedSubmodule b ω U) (η : W →ₗ[K] K)
    (hsource : ∀ x ∈ U, basisGradeProjection b ω s x = x → η (T x) = 0)
    {y : W} (hy : y ∈ U.map T) (hgrade : basisGradeProjection c ν s y = y) :
    η y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  have h := hsource (basisGradeProjection b ω s x) (hU s x hx)
    (basisCoordinateProjection_idempotent b {i | ω i = s} x)
  rwa [hT, hgrade] at h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

/-- Transport `η` to the associated graded Lie algebra using the adapted basis. -/
noncomputable def gradedFrequency (η : L →ₗ[ℚ] ℚ) : F.AssociatedGraded →ₗ[ℚ] ℚ :=
  η.comp (b.repr.symm.toLinearMap.comp (F.associatedGradedBasis b ω hF).repr.toLinearMap)

theorem gradedFrequency_projection (η : L →ₗ[ℚ] ℚ) (j : ℕ) (x : L) :
    F.gradedFrequency b ω hF η (F.gradedPieceProjection b ω hF j x) =
      η (basisGradeProjection b ω j x) := by
  change η (b.repr.symm ((F.associatedGradedBasis b ω hF).repr
    ((F.associatedGradedBasis b ω hF).repr.symm (b.repr (basisGradeProjection b ω j x))))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

include hF in
theorem basisGradeProjection_top (x : F.layer s) : basisGradeProjection b ω s (x : L) = x := by
  have he : {i | ω i = s} = {i | s ≤ ω i} := by
    ext i
    exact ⟨fun h => h.ge, fun h => le_antisymm (F.adaptedBasis_weight_le_step b ω hF i) h⟩
  change basisCoordinateProjection b {i | ω i = s} (x : L) = x
  rw [he]
  exact basisCoordinateProjection_eq_self b _ _ ((hF s) ▸ x.property)

theorem gradedFrequency_top_piece (η : L →ₗ[ℚ] ℚ) (x : F.layer s) :
    F.gradedFrequency b ω hF η (F.associatedGradedPieceMap s x) = η x := by
  rw [← F.gradedPieceProjection_eq_pieceMap b ω hF, F.gradedFrequency_projection,
    F.basisGradeProjection_top b ω hF x]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem gradedFrequency_top_natural (η : M →ₗ[ℚ] ℚ) (x : F.AssociatedGraded)
    (hx : basisGradeProjection (F.associatedGradedBasis e ω hF) ω s x = x) :
    F.gradedFrequency e ω hF (η.comp φ.toLinearMap) x =
      G.gradedFrequency f ν hG η (F.associatedGradedMap G φ hφ x) := by
  obtain ⟨v, rfl⟩ := F.exists_associatedGradedPieceMap_of_pure e ω hF s x hx
  rw [F.associatedGradedMap_piece, F.gradedFrequency_top_piece,
    G.gradedFrequency_top_piece]
  rfl

theorem gradedFrequency_comap_top_zero (η : M →ₗ[ℚ] ℚ)
    (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hzero : ∀ y ∈ U, basisGradeProjection (G.associatedGradedBasis f ν hG) ν s y = y →
      G.gradedFrequency f ν hG η y = 0) :
    ∀ x ∈ U.comap (F.associatedGradedMap G φ hφ),
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω s x = x →
        F.gradedFrequency e ω hF (η.comp φ.toLinearMap) x = 0 := by
  intro x hx hpure
  rw [F.gradedFrequency_top_natural G e ω hF f ν hG φ hφ η x hpure]
  apply hzero _ hx
  exact (F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ s x).symm.trans
    (congrArg (F.associatedGradedMap G φ hφ) hpure)

end Erdos3.NilpotentLieFiltration

end

end OAI
