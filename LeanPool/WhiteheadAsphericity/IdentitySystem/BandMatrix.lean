/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.LetterCoordinates
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Traversal

/-! The weighted band matrix in the two letter signs of each variable. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open OAI.KervaireMatrix Matrix Letters

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- The copy index in each row is a finite initial segment. -/
local instance (C : ClosedDiagram rows D V) [Fintype V] : ∀ i, DecidableEq (C.Copies i) :=
  fun _ => inferInstance

/-- The positive-to-negative block is the weighted permutation defined by
the bands of this color. Self-adjointness determines the reverse block. -/
theorem ClosedDiagram.band_matrix (C : ClosedDiagram rows D V)
    [Fintype D] [Fintype V]
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    (u : D → ℂ) (hu : ∀ d, u d ∈ unitary ℂ)
    (hs : ∀ d, u (C.ribbon.θ d) = star (u d)) :
    ∃ Y : ∀ j, unitary (Matrix (Half rows C.Copies j) (Half rows C.Copies j) ℂ),
      monomial C.ribbon.θ u = Matrix.reindex (C.letterEquiv hw) (C.letterEquiv hw)
        (blockDiagonal' (fun j => fromBlocks 0 (star (Y j).val) (Y j).val 0)) := by
  classical
  let Y := fun j => (⟨monomial (C.bands hw j) (fun y => u (C.letterEquiv hw ⟨j,.inl y⟩)),
      monomial_unitary _ _ (fun _ => hu _)⟩ :
    unitary (Matrix (Half rows C.Copies j) (Half rows C.Copies j) ℂ))
  have entry (j : Fin m) (x y : Half rows C.Copies j) :
      monomial C.ribbon.θ u (C.letterEquiv hw ⟨j,.inr x⟩) (C.letterEquiv hw ⟨j,.inl y⟩) =
        (Y j).val x y := by
    simp [Y, monomial, C.bands_pos]
  have color (j : Fin m) (x : Half rows C.Copies j ⊕ Half rows C.Copies j) :
      C.ribbon.color (C.letterEquiv hw ⟨j,x⟩) = j := by
    cases x with
    | inl x => exact (C.letter_pos hw j x).1
    | inr x => exact (C.letter_neg hw j x).1
  refine ⟨Y, Matrix.ext fun d e => ?_⟩
  obtain ⟨⟨j,x⟩,rfl⟩ := (C.letterEquiv hw).surjective d
  obtain ⟨⟨k,y⟩,rfl⟩ := (C.letterEquiv hw).surjective e
  simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  by_cases h : j = k
  · subst k
    rw [blockDiagonal'_apply_eq]
    rcases x with x | x <;> rcases y with y | y
    · simp [monomial, C.bands_pos]
    · rw [← monomial_selfadjoint _ C.ribbon.involutive _ hs, Matrix.star_apply, entry]
      rfl
    · exact entry j x y
    · simp [monomial, C.bands_neg]
  · have hn : C.letterEquiv hw ⟨j,x⟩ ≠ C.ribbon.θ (C.letterEquiv hw ⟨k,y⟩) := by
      intro he
      exact h (by simpa only [C.ribbon.sameColor, color] using congrArg C.ribbon.color he)
    rw [blockDiagonal'_apply_ne _ _ _ h]
    simp [monomial, hn]

end IdentitySystem.Diagrams
