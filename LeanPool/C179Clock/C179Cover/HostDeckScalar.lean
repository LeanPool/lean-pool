/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualHostScalarImage
public import LeanPool.C179Clock.C179Cover.ActualE3NativeDeckFaithfulness

/-! Host label uniqueness for the exact reverse word match. -/

@[expose] public section

namespace C179Cover

open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-- The generic host scalar distinguishes the actual host deck matrices. -/
theorem actual_host_deck_scalar_injective (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ)
    (hInj : Function.Injective (actualHostScalar Γ u v)) :
    Function.Injective (fun g : Γ => coverScalar u v (actualDeckMatrix (g : PGL(2, ℝ)))) := by
  have readback (g : Γ) : actualHostMatrixReal Γ (hostDeckMatrixOverField Γ g) =
      actualDeckMatrix (g : PGL(2, ℝ)) := by
    ext i j
    rfl
  intro g k hgk
  have h : hostDeckMatrixOverField Γ g = hostDeckMatrixOverField Γ k := hInj (by
    simpa only [actualHostScalar, readback] using hgk)
  apply Subtype.ext
  apply c179_E3_original_deck_injective
  simpa only [readback] using congrArg (actualHostMatrixReal Γ) h

end
end C179Cover
