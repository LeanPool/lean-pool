/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualHostScalarImage
public import LeanPool.C179Clock.C179Cover.NativeGuestWordBases
public import LeanPool.C179Clock.C179Cover.SandwichRank

/-! Appendix E: Calibrated Word Rank81. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem calibrated_original_guest_word_rank81
    (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v₀ : ℍ) (A : Set Λ) (t : Λ)
    (hPatch : ∀ g ∈ wordBall A 85, ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v))
    (h k : Fin 3 → Λ)
    (hh : ∀ i, h i ∈ wordBall A 2) (hk : ∀ j, k j ∈ wordBall A 2)
    (hRows : Submodule.span ℝ (Set.range (fun i => nativeGuestRow Λ u' (h i))) = ⊤)
    (hCols : Submodule.span ℝ (Set.range (fun j => futurePort (k j • (t • v₀)))) = ⊤) :
    let W := wordReachSpan (actualHostField Γ) A
      (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ))) 81
    FiniteDimensional (actualHostField Γ) W ∧ finrank (actualHostField Γ) W ≤ 81 := by
  let U := actualHostScalarImage Γ u v
  let W := wordReachSpan (actualHostField Γ) A
    (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ))) 81
  let r (i : Fin 3) := nativeGuestRow Λ u' (h i)
  let c (j : Fin 3) := futurePort (k j • (t • v₀))
  change FiniteDimensional (actualHostField Γ) W ∧ finrank (actualHostField Γ) W ≤ 81
  let _ : FiniteDimensional (actualHostField Γ) U := actual_host_scalar_image_finite Γ u v
  have hEntries (X : W) (i j : Fin 3) : dotProduct (r i) (X.val.mulVec (c j)) ∈ U := by
    let L : CoverMatrix →ₗ[actualHostField Γ] ℝ := (LinearMap.proj (i,j)).comp
      ((realSandwichLinear r c).restrictScalars (actualHostField Γ))
    have hW : W ≤ Submodule.comap L U := by
      apply Submodule.span_le.2
      rintro _ ⟨g, hg, rfl⟩
      change dotProduct (nativeGuestRow Λ u' (h i))
        ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec (futurePort (k j • (t • v₀)))) ∈ U
      have hMat : actualDeckMatrix (h i : PGL(2, ℝ)) *
          actualDeckMatrix (g : PGL(2, ℝ)) * actualDeckMatrix (k j : PGL(2, ℝ)) =
          actualDeckMatrix (((h i * g * k j : Λ) : PGL(2, ℝ))) := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, actual_deck_mul, actual_deck_mul]
      have coordinates :=
        original_guest_sandwich_coordinates Λ u' (t • v₀) (h i) (k j)
          (actualDeckMatrix (g : PGL(2, ℝ)))
      rw [hMat] at coordinates
      rw [coordinates]
      exact translated_guest_word_scalar_in_actual_host_image Γ Λ u v u' v₀ A t hPatch _
        (original_sandwich_word_mem85 A (hh i) hg (hk j))
    exact hW X.property
  exact sandwich_rank_le_81 (actualHostField Γ) r c hRows hCols W U
    (actual_host_scalar_image_finrank_le Γ u v) hEntries

end
end C179Cover
