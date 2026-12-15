/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model

/-! # Unmarked Train

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.UnmarkedTrain
open Set Matrix Polynomial A62U5.Deck
open scoped UpperHalfPlane MatrixGroups

/-- The paper's actual set of receiver marks. Multiplicity and deck-word
labels are absent: the index is used only to construct its image. -/
@[expose] noncomputable def marks (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) : Set ℝ :=
  range (fun k:Γ=>dist u (k • v))

/-- Set containment of the anonymous recorded guest data on a physical
interval, with the unrestricted full host train on the right, is equivalent
to the fit hypothesis of the native gate. No enumeration or known matching
is an input. No restriction on the host recording interval is introduced. -/
theorem gate_iff (Γ Δ : Subgroup PGL(2, ℝ)) (u v a b : ℍ) (P Q : ℝ[X]) (I : Set ℝ) :
    Q.eval '' (marks Δ a b ∩ I) ⊆ P.eval '' marks Γ u v ↔
      ∀ w:Δ,dist a (w • b)∈I → ∃ k:Γ,P.eval (dist u (k • v))=Q.eval (dist a (w • b)) := by
  constructor
  · intro contained w hw
    obtain ⟨z,⟨k,rfl⟩,hit⟩ := contained ⟨_,⟨⟨w,rfl⟩,hw⟩,rfl⟩
    exact ⟨k,hit⟩
  · rintro fits _ ⟨_,⟨⟨w,rfl⟩,hw⟩,rfl⟩
    obtain ⟨k,hk⟩ := fits w hw
    exact ⟨_,⟨k,rfl⟩,hk⟩

end C179Ax.UnmarkedTrain
